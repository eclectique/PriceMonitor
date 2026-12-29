"""Desktop UI for Price Monitor: theme, small widgets and the main window.

The window is a narrow icon rail plus three pages: Products (the list on the left, everything
about the selected product on the right), Alerts & activity, and Settings.  All monitoring, persistence and Telegram logic stays in
monitor.py; this module only reads the app's state and calls existing
MonitorApp actions, so behaviour is unchanged.  ``m`` is the monitor module
object (passed in to avoid a circular import when monitor runs as __main__).
"""
from __future__ import annotations

import bisect
import csv
import ctypes
import html
import json
import math
import os
import re
import threading
import time
import webbrowser
from datetime import datetime
from typing import Any, Callable, Optional

import tkinter as tk
from tkinter import ttk
import tkinter.font as tkfont

# ---------------------------------------------------------------- palette
BG = "#F3F6F5"
SURFACE = "#FFFFFF"
SURFACE_ALT = "#F8FAF9"
HOVER = "#EAF0EE"
PRESSED = "#DDE6E3"
BORDER = "#DBE3E1"
DIVIDER = "#E6ECEA"
CONTROL_BORDER = "#C9D4D1"
TEXT = "#17211F"
TEXT_2 = "#3A4744"
MUTED = "#5D6B68"
DISABLED = "#8B9794"
ACCENT = "#0D6B5E"
ACCENT_HOVER = "#0A5A4F"
ACCENT_PRESSED = "#084A41"
ACCENT_SOFT = "#E3F0ED"
ACCENT_SOFT_HOVER = "#D3E7E2"
SELECT = "#DCEBE7"
GOOD = "#137A3E"
WARN = "#9A3412"
WARN_SOFT = "#FFF4E5"
WARN_DOT = "#EA7A1A"
BAD = "#BF2424"
SIDEBAR = "#10312C"
SIDEBAR_HOVER = "#183F38"
SIDEBAR_ACTIVE = "#1E4C44"
SIDEBAR_TEXT = "#A9C4BE"
LOG_BG = "#0F1F1C"
LOG_FG = "#D5E0DD"
SOURCE_COLORS = {"hotline": "#0D6B5E", "ekatalog": "#C98A2B"}
SOURCE_LABEL_COLORS = {"hotline": "#0D6B5E", "ekatalog": "#8F5F14"}
OTHER_SOURCE = "#6B5BD2"

FONT = "Segoe UI"
DISPLAY = "Segoe UI"
ICON_FONT: Optional[str] = None

# Segoe Fluent Icons / Segoe MDL2 Assets code points, with plain-text fallbacks.
_ICONS = {
    "products": ("", "▦"), "bell": ("", "•"), "settings": ("", "⚙"),
    "refresh": ("", "↻"), "stop": ("", "■"), "add": ("", "+"),
    "search": ("", "⌕"), "back": ("", "←"), "edit": ("", "✎"),
    "delete": ("", "×"), "check": ("", "✓"), "warning": ("", "!"),
    "tag": ("", "◆"), "pause": ("", "Ⅱ"), "play": ("", "▶"),
    "open": ("", "↗"), "folder": ("", "▤"), "send": ("", "➤"),
    "cart": ("\ue7bf", "▦"), "more": ("\ue712", "…"), "link": ("\ue71b", "⚭"), "filter": ("\ue71c", "▽"),
    "clock": ("", "◷"),
}

# Size of one design pixel in screen pixels (1.25 at 125% Windows scaling).
UI_SCALE = 1.0


def px(value: float) -> int:
    """Design pixels -> screen pixels for the current display scaling."""
    return int(round(value * UI_SCALE))


_PX_OPTIONS = {"padx", "pady", "ipadx", "ipady", "wraplength", "minsize", "pad", "length",
               "spacing1", "spacing2", "spacing3", "lmargin1", "lmargin2", "rmargin"}
_STYLE_PX_OPTIONS = {"padding", "rowheight", "arrowsize", "indicatormargin", "indicatorsize"}


def _scaled(value: Any) -> Any:
    if isinstance(value, bool):
        return value
    if isinstance(value, (int, float)):
        return px(value)
    if isinstance(value, (tuple, list)) and value and all(isinstance(v, (int, float)) and not isinstance(v, bool) for v in value):
        return type(value)(px(v) for v in value)
    return value


def _scale_keys(opts: Any, keys: set) -> Any:
    if not isinstance(opts, dict) or not any(k in keys for k in opts):
        return opts
    return {k: (_scaled(v) if k in keys else v) for k, v in opts.items()}


def install_dpi_scaling(root: tk.Tk, dpi: float) -> float:
    """Scale the whole UI for the display's DPI.

    The process is DPI-aware (see monitor.enable_dpi_awareness), so Windows no longer
    stretches the window bitmap — text is drawn sharp at the real resolution. Fonts are
    given in points and follow `tk scaling`; the layout's pixel sizes (paddings, frame
    and canvas sizes, wrap widths, tree rows and columns, ttk paddings) are scaled here
    in one place instead of at every call site.
    """
    global UI_SCALE
    if getattr(tk.Misc, "_pm_dpi_scaled", False) or not dpi or dpi < 100:
        return UI_SCALE
    UI_SCALE = dpi / 96.0
    tk.Misc._pm_dpi_scaled = True
    try:
        root.tk.call("tk", "scaling", dpi / 72.0)
    except tk.TclError:
        pass

    orig_options = tk.Misc._options

    def _options(self, cnf, kw=None):
        cnf = tk._cnfmerge((cnf, kw)) if kw else tk._cnfmerge(cnf)
        return orig_options(self, _scale_keys(cnf, _PX_OPTIONS))
    tk.Misc._options = _options

    def wrap_size(cls):
        init, conf = cls.__init__, cls.configure

        def __init__(self, *args, **kw):
            args = tuple(_scale_keys(a, {"width", "height"}) if isinstance(a, dict) else a for a in args)
            init(self, *args, **_scale_keys(kw, {"width", "height", "padding"}))

        def configure(self, cnf=None, **kw):
            return conf(self, _scale_keys(cnf, {"width", "height"}), **_scale_keys(kw, {"width", "height", "padding"}))
        cls.__init__, cls.configure, cls.config = __init__, configure, configure

    for cls in (tk.Frame, tk.Canvas, tk.Toplevel, tk.LabelFrame, ttk.Frame):
        wrap_size(cls)

    style_conf = ttk.Style.configure

    def style_configure(self, style, query_opt=None, **kw):
        return style_conf(self, style, query_opt, **_scale_keys(kw, _STYLE_PX_OPTIONS))
    ttk.Style.configure = style_configure

    column = ttk.Treeview.column

    def tree_column(self, col, option=None, **kw):
        return column(self, col, option, **_scale_keys(kw, {"width", "minwidth"}))
    ttk.Treeview.column = tree_column
    return UI_SCALE


UK_MONTHS = ("січ", "лют", "бер", "кві", "тра", "чер", "лип", "сер", "вер", "жов", "лис", "гру")
EN_MONTHS = ("Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec")


def icon(name: str) -> str:
    glyph, fallback = _ICONS.get(name, ("", ""))
    return glyph if ICON_FONT else fallback


def icon_font(size: int = 11):
    return (ICON_FONT, size) if ICON_FONT else (FONT, size)


def setup_theme(root: tk.Misc) -> None:
    """Install the Price Monitor ttk theme (clam-based, light) and fonts."""
    global FONT, DISPLAY, ICON_FONT
    _IMAGE_CACHE.clear()  # pictures belong to the window they were made for
    families = set(tkfont.families(root))
    FONT = "Segoe UI Variable Text" if "Segoe UI Variable Text" in families else "Segoe UI"
    DISPLAY = "Segoe UI Variable Display" if "Segoe UI Variable Display" in families else FONT
    ICON_FONT = "Segoe Fluent Icons" if "Segoe Fluent Icons" in families else ("Segoe MDL2 Assets" if "Segoe MDL2 Assets" in families else None)
    for name in ("TkDefaultFont", "TkTextFont", "TkMenuFont", "TkHeadingFont", "TkCaptionFont", "TkSmallCaptionFont", "TkIconFont", "TkTooltipFont"):
        try:
            tkfont.nametofont(name).configure(family=FONT, size=10 if name not in ("TkSmallCaptionFont", "TkTooltipFont") else 9)
        except Exception:
            pass
    root.option_add("*TCombobox*Listbox.font", (FONT, 10))
    root.option_add("*TCombobox*Listbox.selectBackground", ACCENT)
    root.option_add("*Menu.font", (FONT, 10))
    root.option_add("*Toplevel.background", BG)

    s = ttk.Style(root)
    try:
        s.theme_use("clam")
    except Exception:
        return
    s.configure(".", background=BG, foreground=TEXT, font=(FONT, 10), bordercolor=CONTROL_BORDER,
                lightcolor=SURFACE, darkcolor=SURFACE, troughcolor=BG, focuscolor=ACCENT,
                selectbackground=ACCENT, selectforeground="#FFFFFF", insertcolor=TEXT, arrowcolor=MUTED)
    s.configure("TFrame", background=BG)
    s.configure("Card.TFrame", background=SURFACE)
    s.configure("TLabel", background=BG, foreground=TEXT)
    s.configure("Card.TLabel", background=SURFACE, foreground=TEXT)
    s.configure("Muted.TLabel", background=BG, foreground=MUTED)
    s.configure("CardMuted.TLabel", background=SURFACE, foreground=MUTED)

    # Buttons: neutral, accent (primary), danger, link.
    s.configure("TButton", background=SURFACE, foreground=TEXT, bordercolor=CONTROL_BORDER, lightcolor=SURFACE,
                darkcolor=SURFACE, padding=(12, 6), relief="solid", borderwidth=1, focusthickness=1, focuscolor=SURFACE)
    s.map("TButton", background=[("disabled", SURFACE_ALT), ("pressed", PRESSED), ("active", HOVER)],
          foreground=[("disabled", DISABLED)], bordercolor=[("focus", ACCENT), ("active", "#B7C4C0")],
          lightcolor=[("pressed", PRESSED), ("active", HOVER)], darkcolor=[("pressed", PRESSED), ("active", HOVER)])
    s.configure("Accent.TButton", background=ACCENT, foreground="#FFFFFF", bordercolor=ACCENT, lightcolor=ACCENT,
                darkcolor=ACCENT, font=(FONT, 10, "bold"), padding=(14, 6))
    s.map("Accent.TButton", background=[("pressed", ACCENT_PRESSED), ("active", ACCENT_HOVER)],
          bordercolor=[("pressed", ACCENT_PRESSED), ("active", ACCENT_HOVER)],
          lightcolor=[("pressed", ACCENT_PRESSED), ("active", ACCENT_HOVER)], darkcolor=[("pressed", ACCENT_PRESSED), ("active", ACCENT_HOVER)])
    s.configure("Danger.TButton", foreground=BAD)
    s.configure("Link.TButton", background=SURFACE, foreground=ACCENT_HOVER, bordercolor=SURFACE, lightcolor=SURFACE,
                darkcolor=SURFACE, padding=(4, 2), relief="flat", font=(FONT, 10, "bold"))
    s.map("Link.TButton", foreground=[("active", ACCENT_PRESSED)], background=[("active", SURFACE)],
          bordercolor=[("focus", SURFACE)])
    # Text inputs.
    for widget in ("TEntry", "TSpinbox", "TCombobox"):
        s.configure(widget, fieldbackground=SURFACE, background=SURFACE, foreground=TEXT, bordercolor=CONTROL_BORDER,
                    lightcolor=SURFACE, darkcolor=SURFACE, padding=(8, 5), arrowsize=13)
        s.map(widget, bordercolor=[("focus", ACCENT)], lightcolor=[("focus", ACCENT)], darkcolor=[("focus", ACCENT)],
              fieldbackground=[("readonly", SURFACE), ("disabled", SURFACE_ALT)], foreground=[("disabled", DISABLED)],
              selectbackground=[("readonly", SURFACE)], selectforeground=[("readonly", TEXT)])

    # Check/radio buttons on both the page background and white cards.
    for prefix, bg in (("", BG), ("Card.", SURFACE)):
        for widget in ("TCheckbutton", "TRadiobutton"):
            s.configure(prefix + widget, background=bg, foreground=TEXT, indicatorbackground=SURFACE,
                        indicatorforeground=SURFACE, upperbordercolor=CONTROL_BORDER, lowerbordercolor=CONTROL_BORDER,
                        indicatormargin=(0, 0, 8, 0), padding=(0, 3), focuscolor=bg)
            s.map(prefix + widget, background=[("active", bg)],
                  indicatorbackground=[("selected", ACCENT), ("pressed", ACCENT_SOFT)],
                  upperbordercolor=[("selected", ACCENT)], lowerbordercolor=[("selected", ACCENT)])
    if Image is not None:
        try:
            _rounded_controls(s)
        except tk.TclError:
            pass
    # Smooth, DPI-sized check boxes instead of clam's small drawn cross.
    if Image is not None:
        try:
            img = {k: _checkbox_image(k) for k in ("off", "off_hover", "on", "on_hover", "disabled")}
            s.element_create("PM.Checkbutton.indicator", "image", img["off"], ("disabled", img["disabled"]),
                             ("selected", "active", img["on_hover"]), ("selected", img["on"]), ("active", img["off_hover"]), sticky="")
            layout = [("Checkbutton.padding", {"sticky": "nswe", "children": [
                ("PM.Checkbutton.indicator", {"side": "left", "sticky": ""}),
                ("Checkbutton.focus", {"side": "left", "sticky": "w", "children": [("Checkbutton.label", {"sticky": "nswe"})]})]})]
            for prefix in ("", "Card."):
                s.layout(prefix + "TCheckbutton", layout)
        except tk.TclError:
            pass

    # Tables.
    s.configure("Treeview", background=SURFACE, fieldbackground=SURFACE, foreground=TEXT, rowheight=32,
                bordercolor=SURFACE, lightcolor=SURFACE, darkcolor=SURFACE, borderwidth=0, font=(FONT, 10))
    s.map("Treeview", background=[("selected", SELECT)], foreground=[("selected", TEXT)])
    s.configure("Treeview.Heading", background=SURFACE_ALT, foreground=MUTED, font=(FONT, 9, "bold"), relief="flat",
                bordercolor=DIVIDER, lightcolor=SURFACE_ALT, darkcolor=SURFACE_ALT, padding=(10, 7))
    s.map("Treeview.Heading", background=[("active", HOVER)], lightcolor=[("active", HOVER)], darkcolor=[("active", HOVER)])
    s.configure("Activity.Treeview", rowheight=40)
    s.configure("Treeview.Cell", padding=(10, 0))
    s.layout("Treeview", [("Treeview.treearea", {"sticky": "nswe"})])

    # Scrollbars: thin, low-contrast, without arrow buttons.
    for orient in ("Vertical", "Horizontal"):
        s.layout(f"{orient}.TScrollbar", [(f"{orient}.Scrollbar.trough", {"sticky": "ns" if orient == "Vertical" else "we", "children": [
            (f"{orient}.Scrollbar.thumb", {"expand": "1", "sticky": "nswe"})]})])
        for name, track in ((f"{orient}.TScrollbar", SURFACE), (f"Page.{orient}.TScrollbar", BG)):
            thumb = "#C9D4D1"
            s.configure(name, background=thumb, troughcolor=track, bordercolor=track, lightcolor=thumb, darkcolor=thumb, gripcount=0, arrowsize=11)
            s.map(name, **{option: [("disabled", track), ("active", "#A9B7B3")] for option in ("background", "lightcolor", "darkcolor")})  # disabled: nothing to scroll

    # Remaining widgets used by secondary windows.
    s.configure("TLabelframe", background=BG, bordercolor=BORDER, lightcolor=BG, darkcolor=BG, relief="solid")
    s.configure("TLabelframe.Label", background=BG, foreground=TEXT_2, font=(FONT, 10, "bold"))
    s.configure("TNotebook", background=BG, bordercolor=BORDER, tabmargins=(0, 4, 0, 0))
    s.configure("TNotebook.Tab", background=PRESSED, foreground=TEXT_2, padding=(14, 6), bordercolor=BORDER)
    s.map("TNotebook.Tab", background=[("selected", SURFACE)], foreground=[("selected", TEXT)])
    s.configure("TPanedwindow", background=BG)
    s.configure("Sash", sashthickness=6, gripcount=0, background=BG)
    s.configure("TSeparator", background=DIVIDER)


def _rounded_controls(s: ttk.Style) -> None:
    """Give buttons and fields rounded, anti-aliased corners (nine-slice pictures instead of clam's square borders)."""
    def element(name: str, normal: Any, *states: Any) -> None:
        s.element_create(name, "image", normal, *states, border=px(8), padding=0, width=px(16), height=px(16), sticky="nswe")

    square = s.layout("TButton")
    s.layout("Link.TButton", square)
    element("PM.Button.border", box_image(SURFACE, CONTROL_BORDER), ("disabled", box_image(SURFACE_ALT, BORDER)),
            ("pressed", box_image(PRESSED, CONTROL_BORDER)), ("focus", box_image(SURFACE, ACCENT, 2)), ("active", box_image(HOVER, CONTROL_BORDER)))
    element("PM.Accent.border", box_image(ACCENT, ACCENT), ("disabled", box_image(CONTROL_BORDER, CONTROL_BORDER)),
            ("pressed", box_image(ACCENT_PRESSED, ACCENT_PRESSED)), ("focus", box_image(ACCENT, "#8CC7BC", 2)), ("active", box_image(ACCENT_HOVER, ACCENT_HOVER)))
    for style, border in (("TButton", "PM.Button.border"), ("Accent.TButton", "PM.Accent.border")):
        s.layout(style, [(border, {"sticky": "nswe", "children": [("Button.padding", {"sticky": "nswe", "children": [
            ("Button.label", {"sticky": "nswe"})]})]})])
        s.configure(style, background=SURFACE)  # only the tips of the corners show it
        s.map(style, background=[])

    element("PM.field", box_image(SURFACE, CONTROL_BORDER), ("disabled", box_image(SURFACE_ALT, BORDER)), ("focus", box_image(SURFACE, ACCENT, 1.5)))
    for name, up in (("PM.Combobox.downarrow", False), ("PM.Spinbox.uparrow", True), ("PM.Spinbox.downarrow", False)):
        s.element_create(name, "image", chevron_image(MUTED, up, tall="Combobox" in name), sticky="")
    s.layout("TEntry", [("PM.field", {"sticky": "nswe", "children": [("Entry.padding", {"sticky": "nswe", "children": [
        ("Entry.textarea", {"sticky": "nswe"})]})]})])
    s.layout("TCombobox", [("PM.field", {"sticky": "nswe", "children": [("PM.Combobox.downarrow", {"side": "right", "sticky": "ns"}),
        ("Combobox.padding", {"expand": "1", "sticky": "nswe", "children": [("Combobox.textarea", {"sticky": "nswe"})]})]})])
    s.layout("TSpinbox", [("PM.field", {"side": "top", "sticky": "we", "children": [
        ("null", {"side": "right", "sticky": "", "children": [("PM.Spinbox.uparrow", {"side": "top", "sticky": "e"}), ("PM.Spinbox.downarrow", {"side": "bottom", "sticky": "e"})]}),
        ("Spinbox.padding", {"sticky": "nswe", "children": [("Spinbox.textarea", {"sticky": "nswe"})]})]})])
    s.layout("Field.TFrame", [("PM.field", {"sticky": "nswe"})])


# ---------------------------------------------------------------- widgets
def card(parent: tk.Misc, **grid_or_pack) -> tk.Frame:
    return tk.Frame(parent, bg=SURFACE, highlightthickness=1, highlightbackground=BORDER, highlightcolor=BORDER, bd=0)


def label(parent: tk.Misc, text: str = "", *, bg: str = SURFACE, fg: str = TEXT, size: int = 10, weight: str = "normal",
          font: Optional[str] = None, textvariable=None, wrap: int = 0, justify: str = "left", **kw) -> tk.Label:
    opts: dict[str, Any] = dict(bg=bg, fg=fg, font=(font or FONT, size, weight), anchor="w", justify=justify, bd=0, padx=0)
    if textvariable is not None:
        opts["textvariable"] = textvariable
    else:
        opts["text"] = text
    if wrap:
        opts["wraplength"] = wrap
    opts.update(kw)
    return tk.Label(parent, **opts)


try:
    from PIL import Image, ImageDraw, ImageTk
except Exception:  # pragma: no cover - Pillow is bundled with the app
    Image = ImageDraw = ImageTk = None

_IMAGE_CACHE: dict[tuple, Any] = {}


def _rgb(colour: str) -> tuple[int, int, int]:
    colour = colour.lstrip("#")
    return int(colour[0:2], 16), int(colour[2:4], 16), int(colour[4:6], 16)


def _aa_image(key: tuple, size: tuple[int, int], bg: str, draw: Callable) -> Any:
    """Draw at 4x and downscale with LANCZOS: anti-aliased shapes Tk's canvas cannot draw."""
    if key in _IMAGE_CACHE:
        return _IMAGE_CACHE[key]
    out = (px(size[0]), px(size[1]))
    sc = 4 * out[0] / size[0]  # drawing units per design pixel
    img = Image.new("RGBA", (out[0] * 4, out[1] * 4), _rgb(bg) + (255,))
    draw(ImageDraw.Draw(img), sc)
    photo = ImageTk.PhotoImage(img.resize(out, Image.LANCZOS))
    _IMAGE_CACHE[key] = photo
    return photo


def _switch_image(on: bool, hover: bool, focus: bool, bg: str) -> Any:
    w, h = _ToggleImage.W, _ToggleImage.H

    def paint(d, sc):
        if focus:
            d.rounded_rectangle([0, 0, w * sc - 1, h * sc - 1], radius=h * sc / 2, outline=_rgb("#A9D3CB"), width=2 * sc)
        track = (ACCENT_HOVER if hover else ACCENT) if on else ("#9FAEA9" if hover else "#B7C4C0")
        x0, y0, x1, y1 = 2 * sc, 2 * sc, (w - 2) * sc - 1, (h - 2) * sc - 1
        d.rounded_rectangle([x0, y0, x1, y1], radius=(y1 - y0) / 2, fill=_rgb(track))
        k = (h - 8) * sc
        kx = (x1 - 2 * sc - k) if on else (x0 + 2 * sc)
        ky = y0 + 2 * sc
        d.ellipse([kx, ky + sc // 2, kx + k, ky + k + sc // 2], fill=(0, 0, 0, 38))
        d.ellipse([kx, ky, kx + k, ky + k], fill=(255, 255, 255, 255))
    return _aa_image(("switch", on, hover, focus, bg), (w, h), bg, paint)


def dot_image(colour: str, bg: str, size: int = 10) -> Any:
    if Image is None:
        return None
    return _aa_image(("dot", colour, bg, size), (size, size), bg,
                     lambda d, sc: d.ellipse([sc, sc, size * sc - sc - 1, size * sc - sc - 1], fill=_rgb(colour)))


def check_image(colour: str, bg: str, size: int = 12) -> Any:
    """Smooth check mark (Segoe UI has no ✓ glyph, and Tk's fallback font can be a bitmap one)."""
    if Image is None:
        return None
    return _aa_image(("check", colour, bg, size), (size, size), bg,
                     lambda d, sc: d.line([(0.14 * size * sc, 0.54 * size * sc), (0.40 * size * sc, 0.78 * size * sc), (0.88 * size * sc, 0.24 * size * sc)],
                                          fill=_rgb(colour), width=max(2, int(0.17 * size * sc)), joint="curve"))


def box_image(fill: str, edge: str, line: float = 1, radius: int = 6) -> Any:
    """Rounded rectangle with see-through corners, stretched by ttk as a nine-slice picture."""
    key = ("box", fill, edge, line, radius, UI_SCALE)
    if key not in _IMAGE_CACHE:
        w, h, sc = px(48), px(32), 4
        img = Image.new("RGBA", (w * sc, h * sc), (0, 0, 0, 0))
        ImageDraw.Draw(img).rounded_rectangle([0, 0, w * sc - 1, h * sc - 1], radius=px(radius) * sc, fill=_rgb(fill),
                                              outline=_rgb(edge), width=max(1, round(line * UI_SCALE)) * sc)
        _IMAGE_CACHE[key] = ImageTk.PhotoImage(img.resize((w, h), Image.LANCZOS))
    return _IMAGE_CACHE[key]


def chevron_image(colour: str, up: bool = False, tall: bool = True) -> Any:
    key = ("chevron", colour, up, tall, UI_SCALE)
    if key not in _IMAGE_CACHE:
        w, h, sc = px(24), px(18 if tall else 10), 4
        img = Image.new("RGBA", (w * sc, h * sc), (0, 0, 0, 0))
        cx, cy, r = w * sc * 0.42, h * sc / 2, (4 if tall else 3.2) * UI_SCALE * sc
        dy = (r / 2) * (1 if up else -1)
        ImageDraw.Draw(img).line([(cx - r, cy + dy), (cx, cy - dy), (cx + r, cy + dy)], fill=_rgb(colour), width=int(1.5 * UI_SCALE * sc), joint="curve")
        _IMAGE_CACHE[key] = ImageTk.PhotoImage(img.resize((w, h), Image.LANCZOS))
    return _IMAGE_CACHE[key]


def tile_image(colour: str, bg: str, size: int = 44) -> Any:
    if Image is None:
        return None
    return _aa_image(("tile", colour, bg, size), (size, size), bg,
                     lambda d, sc: d.rounded_rectangle([0, 0, size * sc - 1, size * sc - 1], radius=8 * sc, fill=_rgb(colour)))


def _checkbox_image(state: str) -> Any:
    """Check box indicator (16 design px + 8 px gap before the label), transparent background."""
    key = ("checkbox", state, UI_SCALE)
    if key in _IMAGE_CACHE:
        return _IMAGE_CACHE[key]
    box, gap = 16, 8
    out = (px(box + gap), px(box))
    sc = 4 * out[1] / box
    img = Image.new("RGBA", (out[0] * 4, out[1] * 4), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    edge = 1.5 * sc
    rect = [edge / 2, edge / 2, box * sc - edge / 2 - 1, box * sc - edge / 2 - 1]
    hover = state.endswith("hover")
    if state == "disabled":
        d.rounded_rectangle(rect, radius=4 * sc, fill=_rgb(HOVER), outline=_rgb(CONTROL_BORDER), width=int(edge))
    elif state.startswith("on"):
        d.rounded_rectangle(rect, radius=4 * sc, fill=_rgb(ACCENT_HOVER if hover else ACCENT))
        d.line([(3.8 * sc, 8.3 * sc), (6.7 * sc, 11.2 * sc), (12.3 * sc, 5.0 * sc)], fill=(255, 255, 255, 255), width=int(2 * sc), joint="curve")
    else:
        d.rounded_rectangle(rect, radius=4 * sc, fill=(255, 255, 255, 255), outline=_rgb(ACCENT if hover else CONTROL_BORDER), width=int(edge))
    photo = ImageTk.PhotoImage(img.resize(out, Image.LANCZOS))
    _IMAGE_CACHE[key] = photo
    return photo


def nice_ticks(lo: float, hi: float, count: int = 4) -> list[float]:
    """Round axis values (e.g. 44 000, 46 000 …) that cover lo..hi."""
    span = max(hi - lo, 1.0)
    raw = span / max(count, 1)
    mag = 10 ** math.floor(math.log10(raw))
    step = mag
    for f in (1, 2, 2.5, 5, 10):
        step = f * mag
        if mag >= 1 and step % 1:
            continue  # prices are whole numbers
        if step >= raw:
            break
    start = math.floor(lo / step) * step
    end = math.ceil(hi / step) * step
    if end - start < step:
        end = start + step
    ticks, v = [], start
    while v <= end + step * 0.001:
        ticks.append(v)
        v += step
    return ticks


def monotone_curve(pts: list[tuple[float, float]], samples: int = 14) -> list[tuple[float, float]]:
    """Smooth a polyline with monotone cubic (Fritsch–Carlson) interpolation.

    The curve passes through every point and never overshoots between them, so it
    looks smooth without inventing prices that were never seen.
    """
    n = len(pts)
    if n < 3:
        return list(pts)
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    d = [(ys[i + 1] - ys[i]) / (xs[i + 1] - xs[i]) if xs[i + 1] != xs[i] else 0.0 for i in range(n - 1)]
    mt = [0.0] * n
    mt[0], mt[-1] = d[0], d[-1]
    for i in range(1, n - 1):
        mt[i] = 0.0 if d[i - 1] * d[i] <= 0 else (d[i - 1] + d[i]) / 2
    for i in range(n - 1):
        if d[i] == 0:
            mt[i] = mt[i + 1] = 0.0
            continue
        a, b = mt[i] / d[i], mt[i + 1] / d[i]
        s = a * a + b * b
        if s > 9:
            t = 3 / math.sqrt(s)
            mt[i], mt[i + 1] = t * a * d[i], t * b * d[i]
    out = []
    for i in range(n - 1):
        hseg = xs[i + 1] - xs[i]
        for k in range(samples):
            t = k / samples
            t2, t3 = t * t, t * t * t
            h00, h10, h01, h11 = 2 * t3 - 3 * t2 + 1, t3 - 2 * t2 + t, -2 * t3 + 3 * t2, t3 - t2
            out.append((xs[i] + t * hseg, h00 * ys[i] + h10 * hseg * mt[i] + h01 * ys[i + 1] + h11 * hseg * mt[i + 1]))
    out.append(pts[-1])
    return out


def render_chart_image(w: int, h: int, plot: tuple[float, float, float, float], tick_ys: list[float],
                       series: list[tuple[str, list[tuple[float, float]]]], as_photo: bool = True, target_y: Optional[float] = None) -> Any:
    """Anti-aliased chart body (grid, smooth lines, a dot on the latest price) as a Tk image.

    Drawn at 2x and box-reduced; text labels are added by the caller on the canvas.
    """
    try:
        sc = 2
        size = (w * sc, h * sc)
        x0, x1 = plot[0] * sc, plot[2] * sc
        bg = _rgb(SURFACE)
        img = Image.new("RGB", size, bg)
        curves = [(_rgb(colour), [(x * sc, y * sc) for x, y in monotone_curve(pts)]) for colour, pts in series if pts]
        d = ImageDraw.Draw(img)
        for y in tick_ys:
            d.line([(x0, y * sc), (x1, y * sc)], fill=_rgb(DIVIDER), width=sc)
        if target_y is not None:
            dash, x = 7 * UI_SCALE * sc, x0
            while x < x1:
                d.line([(x, target_y * sc), (min(x + dash, x1), target_y * sc)], fill=_rgb(ACCENT), width=max(2, int(1.4 * UI_SCALE * sc)))
                x += dash * 1.7
        for rgb, curve in curves:
            if len(curve) >= 2:
                lw = int(2.4 * UI_SCALE * sc)
                d.line(curve, fill=rgb, width=lw, joint="curve")
                for cx, cy in (curve[0], curve[-1]):
                    d.ellipse([cx - lw / 2, cy - lw / 2, cx + lw / 2, cy + lw / 2], fill=rgb)
        for rgb, curve in curves:
            ex, ey = curve[-1]
            r = 4.5 * UI_SCALE * sc
            d.ellipse([ex - r, ey - r, ex + r, ey + r], fill=rgb)
        img = img.reduce(sc)
        return ImageTk.PhotoImage(img) if as_photo else img
    except Exception:
        return None


class _ToggleImage(tk.Label):
    """Anti-aliased switch (Pillow-rendered images) bound to a BooleanVar."""

    W, H = 34, 20

    def __init__(self, parent: tk.Misc, variable: tk.BooleanVar, bg: str = SURFACE, command: Optional[Callable] = None):
        super().__init__(parent, bg=bg, bd=0, highlightthickness=0, cursor="hand2", takefocus=1, padx=0, pady=0)
        self.var, self.command, self.bg = variable, command, bg
        self._hover = False
        self.bind("<Button-1>", self.toggle)
        self.bind("<space>", self.toggle)
        self.bind("<Enter>", lambda _e: self._set_hover(True))
        self.bind("<Leave>", lambda _e: self._set_hover(False))
        self.bind("<FocusIn>", lambda _e: self._draw())
        self.bind("<FocusOut>", lambda _e: self._draw())
        self._trace = variable.trace_add("write", lambda *_: self._draw())
        self.bind("<Destroy>", self._untrace, add="+")
        self._draw()

    def _untrace(self, _event=None):
        try:
            self.var.trace_remove("write", self._trace)
        except Exception:
            pass

    def _set_hover(self, hover: bool):
        self._hover = hover
        self._draw()

    def toggle(self, _event=None):
        self.var.set(not bool(self.var.get()))
        if self.command:
            self.command()
        return "break"

    def _draw(self):
        try:
            focus = self.focus_get() is self
        except Exception:
            focus = False
        try:
            self.configure(image=_switch_image(bool(self.var.get()), self._hover, focus, self.bg))
        except tk.TclError:
            pass


class _ToggleCanvas(tk.Canvas):
    """Fallback switch for builds without Pillow."""

    W, H = 34, 20

    def __init__(self, parent: tk.Misc, variable: tk.BooleanVar, bg: str = SURFACE, command: Optional[Callable] = None):
        super().__init__(parent, width=self.W, height=self.H, bg=bg, highlightthickness=0, bd=0, cursor="hand2", takefocus=1)
        self.var = variable
        self.command = command
        self.bind("<Button-1>", self.toggle)
        self.bind("<space>", self.toggle)
        self.bind("<FocusIn>", lambda _e: self._draw())
        self.bind("<FocusOut>", lambda _e: self._draw())
        self._trace = variable.trace_add("write", lambda *_: self._draw())
        self.bind("<Destroy>", self._untrace, add="+")
        self._draw()

    def _untrace(self, _event=None):
        try:
            self.var.trace_remove("write", self._trace)
        except Exception:
            pass

    def toggle(self, _event=None):
        self.var.set(not bool(self.var.get()))
        if self.command:
            self.command()
        return "break"

    def _draw(self):
        try:
            self.delete("all")
        except tk.TclError:
            return
        on = bool(self.var.get())
        w, h = self.W, self.H
        track = ACCENT if on else "#B7C4C0"
        if self.focus_get() is self:
            self.create_oval(0, 0, h, h, outline=ACCENT_SOFT_HOVER, width=2)
        r = h - 2
        self.create_oval(1, 1, 1 + r, 1 + r, fill=track, outline=track)
        self.create_oval(w - 1 - r, 1, w - 1, 1 + r, fill=track, outline=track)
        self.create_rectangle(1 + r / 2, 1, w - 1 - r / 2, 1 + r, fill=track, outline=track)
        k = r - 6
        x0 = (w - 4 - k) if on else 4
        self.create_oval(x0, 4, x0 + k, 4 + k, fill="#FFFFFF", outline="#FFFFFF")


def ToggleSwitch(parent: tk.Misc, variable: tk.BooleanVar, bg: str = SURFACE, command: Optional[Callable] = None):
    """Smooth switch when Pillow is available, plain canvas switch otherwise."""
    cls = _ToggleImage if Image is not None else _ToggleCanvas
    return cls(parent, variable, bg=bg, command=command)


class Segmented(tk.Frame):
    """Pill-style segmented control. ``on_change(key)`` fires on click."""

    def __init__(self, parent: tk.Misc, options: list[tuple[str, str]], on_change: Callable[[str], None],
                 bg: str = PRESSED, outer_bg: str = BG, value: Optional[str] = None):
        super().__init__(parent, bg=bg, padx=3, pady=3)
        self.on_change = on_change
        self.buttons: dict[str, tk.Label] = {}
        self.bg = bg
        for key, text in options:
            b = tk.Label(self, text=text, bg=bg, fg=TEXT_2, font=(FONT, 10), padx=12, pady=4, cursor="hand2")
            b.pack(side="left", padx=(0, 2))
            b.bind("<Button-1>", lambda _e, k=key: self.select(k, fire=True))
            self.buttons[key] = b
        self.value = value or (options[0][0] if options else "")
        self.select(self.value)

    def select(self, key: str, fire: bool = False):
        self.value = key
        for k, b in self.buttons.items():
            if k == key:
                b.configure(bg=SURFACE, fg=TEXT, font=(FONT, 10, "bold"))
            else:
                b.configure(bg=self.bg, fg=TEXT_2, font=(FONT, 10))
        if fire:
            self.on_change(key)


def font_of(widget: tk.Misc, size: int, weight: str = "normal", family: Optional[str] = None) -> tkfont.Font:
    """Font object for measuring text (one per window; creating them is slow)."""
    fonts = widget._root().__dict__.setdefault("_pm_fonts", {})
    key = (family or FONT, size, weight)
    if key not in fonts:
        fonts[key] = tkfont.Font(root=widget._root(), family=key[0], size=size, weight=weight)
    return fonts[key]


def fit_text(font: tkfont.Font, text: str, width: float) -> str:
    """The text, shortened with an ellipsis when it is wider than ``width`` screen pixels."""
    if font.measure(text) <= width:
        return text
    lo, hi = 0, len(text)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if font.measure(text[:mid].rstrip() + "…") <= width:
            lo = mid
        else:
            hi = mid - 1
    return text[:lo].rstrip() + "…"


class Tooltip:
    """Small label next to a control that has only an icon. ``text`` may be a function."""

    def __init__(self, widget: tk.Misc, text: Any, side: str = "right"):
        self.widget, self.text, self.side = widget, text, side
        self.job: Any = None
        self.win: Optional[tk.Toplevel] = None
        widget.bind("<Enter>", self._wait, add="+")
        for event in ("<Leave>", "<Button>", "<Destroy>", "<Unmap>"):
            widget.bind(event, self.hide, add="+")

    def _wait(self, _event=None) -> None:
        self.hide()
        self.job = self.widget.after(350, self.show)

    def show(self) -> None:
        self.job = None
        w = self.widget
        text = self.text() if callable(self.text) else self.text
        if not text or not w.winfo_viewable():
            return
        self.win = win = tk.Toplevel(w)
        win.withdraw()
        win.overrideredirect(True)
        win.attributes("-topmost", True)
        tk.Label(win, text=text, bg=TEXT, fg="#FFFFFF", font=(FONT, 9), padx=9, pady=5, justify="left").pack()
        win.update_idletasks()
        if self.side == "right":
            x, y = w.winfo_rootx() + w.winfo_width() + px(8), w.winfo_rooty() + (w.winfo_height() - win.winfo_reqheight()) // 2
        else:
            x, y = w.winfo_rootx() + (w.winfo_width() - win.winfo_reqwidth()) // 2, w.winfo_rooty() + w.winfo_height() + px(6)
        win.geometry(f"+{max(0, x)}+{max(0, y)}")
        win.deiconify()

    def hide(self, _event=None) -> None:
        if self.job is not None:
            try:
                self.widget.after_cancel(self.job)
            except tk.TclError:
                pass
            self.job = None
        if self.win is not None:
            try:
                self.win.destroy()
            except tk.TclError:
                pass
            self.win = None


class Tabs(tk.Frame):
    """Text tabs with a line under the chosen one. ``on_change(key)`` fires on click."""

    def __init__(self, parent: tk.Misc, options: list[tuple[str, str]], on_change: Callable[[str], None], bg: str = SURFACE, value: str = ""):
        super().__init__(parent, bg=bg)
        self.on_change, self.bg, self.value = on_change, bg, value or options[0][0]
        self.items: dict[str, tuple[tk.Label, tk.Frame]] = {}
        for i, (key, text) in enumerate(options):
            box = tk.Frame(self, bg=bg)
            box.pack(side="left", padx=(0 if i == 0 else 20, 0))
            # The bold copy keeps the width, so the tabs do not move when another one is chosen.
            text_lbl = tk.Label(box, text=text, bg=bg, font=(FONT, 10), cursor="hand2", bd=0, padx=0, pady=4)
            text_lbl.pack()
            line = tk.Frame(box, bg=bg, height=2, width=font_of(self, 10, "bold").measure(text) / UI_SCALE)
            line.pack(fill="x")
            text_lbl.bind("<Button-1>", lambda _e, k=key: self.select(k, fire=True))
            text_lbl.bind("<Enter>", lambda _e, w=text_lbl: w.configure(fg=TEXT))
            text_lbl.bind("<Leave>", lambda _e: self.select(self.value))
            self.items[key] = (text_lbl, line)
        self.select(self.value)

    def select(self, key: str, fire: bool = False) -> None:
        self.value = key
        for k, (text_lbl, line) in self.items.items():
            text_lbl.configure(fg=TEXT if k == key else MUTED, font=(FONT, 10, "bold" if k == key else "normal"))
            line.configure(bg=ACCENT if k == key else self.bg)
        if fire:
            self.on_change(key)


class IconEntry(ttk.Frame):
    """Rounded text field with an icon and a grey hint while it is empty."""

    def __init__(self, parent: tk.Misc, glyph: str, variable: tk.StringVar, hint: str = ""):
        super().__init__(parent, style="Field.TFrame", padding=(10, 2, 8, 2))
        self.var = variable
        tk.Label(self, text=icon(glyph), bg=SURFACE, fg=MUTED, font=icon_font(11), bd=0).pack(side="left", padx=(2, 8), pady=6)
        self.entry = tk.Entry(self, textvariable=variable, bd=0, relief="flat", highlightthickness=0, bg=SURFACE, fg=TEXT, insertbackground=TEXT, font=(FONT, 10))
        self.entry.pack(side="left", fill="x", expand=True)
        self.hint = tk.Label(self.entry, text=hint, bg=SURFACE, fg=MUTED, font=(FONT, 10), bd=0, padx=0, pady=0, cursor="xterm")
        self.hint.bind("<Button-1>", lambda _e: self.entry.focus_set())
        self.entry.bind("<FocusIn>", lambda _e: self.state(["focus"]), add="+")
        self.entry.bind("<FocusOut>", lambda _e: self.state(["!focus"]), add="+")
        variable.trace_add("write", lambda *_: self._show_hint())
        self._show_hint()

    def _show_hint(self) -> None:
        try:
            if self.var.get():
                self.hint.place_forget()
            else:
                self.hint.place(x=px(2), rely=0.5, anchor="w")
        except tk.TclError:
            pass


class ProductList(tk.Frame):
    """Products as two-line rows on one canvas. It answers the few Treeview calls the app uses."""

    ROW = 73

    def __init__(self, parent: tk.Misc):
        super().__init__(parent, bg=BG)
        self.canvas = tk.Canvas(self, bg=BG, highlightthickness=0, bd=0, takefocus=1, width=10, height=10)
        self.vsb = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview, style="Page.Vertical.TScrollbar")
        self.canvas.configure(yscrollcommand=self.vsb.set)
        self.canvas.grid(row=0, column=0, sticky="nsew")
        self.vsb.grid(row=0, column=1, sticky="ns")
        self.vsb.grid_remove()
        self.rowconfigure(0, weight=1)
        self.columnconfigure(0, weight=1)
        self.rows: list[dict] = []
        self.empty_text = ""
        self._selected = ""
        self._hover = -1
        c = self.canvas
        c.bind("<Configure>", lambda _e: self._draw())
        c.bind("<Button-1>", self._click)
        c.bind("<Motion>", lambda e: self._set_hover(self._index_at(e.y)))
        c.bind("<Leave>", lambda _e: self._set_hover(-1))
        c.bind("<MouseWheel>", self._wheel)
        for key, step in (("<Up>", -1), ("<Down>", 1), ("<Prior>", -6), ("<Next>", 6), ("<Home>", -10 ** 6), ("<End>", 10 ** 6)):
            c.bind(key, lambda _e, n=step: self._move(n))
        for event in ("<FocusIn>", "<FocusOut>"):
            c.bind(event, lambda _e: self._draw(), add="+")

    # The Treeview calls.
    def get_children(self) -> tuple:
        return tuple(r["id"] for r in self.rows)

    def exists(self, pid: str) -> bool:
        return any(r["id"] == str(pid) for r in self.rows)

    def selection(self) -> tuple:
        return (self._selected,) if self._selected else ()

    def selection_set(self, pid: str) -> None:
        """The selected product may be hidden by the current filter; it stays selected."""
        if str(pid) != self._selected:
            self._selected = str(pid)
            self._draw()
            self.event_generate("<<TreeviewSelect>>")

    def focus(self, pid: Optional[str] = None) -> None:
        self.canvas.focus_set()

    def identify_row(self, y: int) -> str:
        i = self._index_at(y)
        return self.rows[i]["id"] if i >= 0 else ""

    def see(self, pid: str) -> None:
        i = self.index(pid)
        total, view = len(self.rows) * px(self.ROW), self.canvas.winfo_height()
        if i < 0 or total <= view:
            return
        top, y = self.canvas.canvasy(0), i * px(self.ROW)
        # The list scrolls in half rows: go to a full step beyond the row, or its edge stays hidden.
        step = max(1, px(self.ROW) // 2)
        if y < top:
            self.canvas.yview_moveto(y // step * step / total)
        elif y + px(self.ROW) > top + view:
            self.canvas.yview_moveto(math.ceil((y + px(self.ROW) - view) / step) * step / total)

    def index(self, pid: str) -> int:
        return next((i for i, r in enumerate(self.rows) if r["id"] == str(pid)), -1)

    def set_rows(self, rows: list[dict], selected: str = "", empty_text: str = "") -> None:
        """Show these rows. Does not report a selection: the caller already knows it."""
        self.rows, self._selected, self.empty_text = rows, str(selected or ""), empty_text
        self._draw()

    # Input.
    def _index_at(self, y: int) -> int:
        i = int(self.canvas.canvasy(y) // px(self.ROW))
        return i if 0 <= i < len(self.rows) else -1

    def _click(self, event) -> None:
        self.canvas.focus_set()
        pid = self.identify_row(event.y)
        if pid:
            self.selection_set(pid)

    def _move(self, step: int) -> str:
        if self.rows:
            i = self.index(self._selected)
            pid = self.rows[min(max(i + step, 0), len(self.rows) - 1) if i >= 0 else 0]["id"]
            self.selection_set(pid)
            self.see(pid)
        return "break"

    def _wheel(self, event) -> str:
        if len(self.rows) * px(self.ROW) > self.canvas.winfo_height():
            self.canvas.yview_scroll(int(-event.delta / 120), "units")
            self._set_hover(self._index_at(event.y))
        return "break"

    def _set_hover(self, i: int) -> None:
        if i != self._hover:
            old, self._hover = self._hover, i
            for k in (old, i):
                if 0 <= k < len(self.rows):
                    self.canvas.itemconfigure(f"bg{k}", fill=self._row_bg(k))
            self.canvas.configure(cursor="hand2" if i >= 0 else "")

    def _row_bg(self, i: int) -> str:
        return SURFACE if self.rows[i]["id"] == self._selected else (HOVER if i == self._hover else BG)

    def _draw(self) -> None:
        c, row_h, w = self.canvas, px(self.ROW), self.canvas.winfo_width()
        c.delete("all")
        if w < px(60):
            return  # not laid out yet; <Configure> follows
        total = len(self.rows) * row_h
        c.configure(scrollregion=(0, 0, w, max(total, 1)), yscrollincrement=max(1, row_h // 2))
        if total > c.winfo_height():
            self.vsb.grid()
        else:
            self.vsb.grid_remove()
            c.yview_moveto(0)
        if not self.rows:
            c.create_text(w / 2, px(40), text=self.empty_text, fill=MUTED, font=(FONT, 10), width=w - px(48), justify="center", anchor="n")
            return
        f_name, f_price, f_sub = font_of(c, 11, "bold"), font_of(c, 12, "bold"), font_of(c, 9)
        left, right, gap = px(20), w - px(20), px(12)
        try:
            focused = c.focus_get() is c
        except (tk.TclError, KeyError):
            focused = False
        for i, r in enumerate(self.rows):
            y, on = i * row_h, r["id"] == self._selected
            c.create_rectangle(0, y, w, y + row_h, fill=self._row_bg(i), width=0, tags=f"bg{i}")
            c.create_line(0, y + row_h - 1, w, y + row_h - 1, fill=BORDER)
            if on:
                c.create_rectangle(0, y, px(4), y + row_h - 1, fill=ACCENT, width=0)
                if focused:
                    c.create_rectangle(px(8), y + px(5), w - px(6), y + row_h - px(7), outline=ACCENT_SOFT_HOVER)
            y1, y2 = y + px(26), y + px(49)
            c.create_text(right, y1, text=r["price"], anchor="e", fill=r["price_fg"], font=f_price)
            c.create_text(left, y1, text=fit_text(f_name, r["name"], right - left - gap - f_price.measure(r["price"])), anchor="w", fill=r["name_fg"], font=f_name)
            c.create_text(right, y2, text=r["change"], anchor="e", fill=r["change_fg"], font=f_sub)
            room = right - left - (gap + f_sub.measure(r["change"]) if r["change"] else 0)
            c.create_text(left, y2, text=fit_text(f_sub, r["sub"], room), anchor="w", fill=r["sub_fg"], font=f_sub)


class RowTable(tk.Canvas):
    """Lines of text between hairlines. The first column takes the free width; ``anchors`` is
    "l" or "r" per column. A row is {"cells": [(text, colour, bold)], "command": ..., "note": (text, colour)}."""

    ROW = 38

    def __init__(self, parent: tk.Misc, anchors: str, bg: str = SURFACE):
        super().__init__(parent, bg=bg, highlightthickness=0, bd=0, width=10, height=self.ROW)
        self.anchors, self.bg, self.rows = anchors, bg, []
        self._spans: list[tuple[int, int]] = []
        self._hover = -1
        self._width = 0
        self.bind("<Configure>", lambda e: self._draw() if e.width != self._width else None)
        self.bind("<Motion>", lambda e: self._set_hover(e.y))
        self.bind("<Leave>", lambda _e: self._set_hover(-1))
        self.bind("<Button-1>", self._click)

    def set_rows(self, rows: list[dict]) -> None:
        self.rows = rows
        self._draw()

    def _row_at(self, y: int) -> int:
        i = next((k for k, (a, b) in enumerate(self._spans) if a <= y < b), -1)
        return i if i >= 0 and self.rows[i].get("command") else -1

    def _set_hover(self, y: int) -> None:
        i = self._row_at(y)
        if i != self._hover:
            for k, fill in ((self._hover, self.bg), (i, HOVER)):
                if k >= 0:
                    self.itemconfigure(f"bg{k}", fill=fill)
            self._hover = i
            self.configure(cursor="hand2" if i >= 0 else "")

    def _click(self, event) -> None:
        i = self._row_at(event.y)
        if i >= 0:
            self.rows[i]["command"]()

    def _draw(self) -> None:
        w = self._width = self.winfo_width()
        self.delete("all")
        self._spans, self._hover = [], -1
        if w < px(60):
            return
        fonts = {b: font_of(self, 10, "bold" if b else "normal") for b in (False, True)}
        n, gap = len(self.anchors), px(16)
        widths = [max([fonts[bool(r["cells"][k][2])].measure(r["cells"][k][0]) for r in self.rows if len(r["cells"]) > k] or [0]) for k in range(n)]
        widths[0] = max(px(60), w - sum(x + gap for x in widths[1:]))
        y = 0
        for i, r in enumerate(self.rows):
            top, y = y, y + px(self.ROW)
            self.create_rectangle(0, top, w, y, fill=self.bg, width=0, tags=f"bg{i}")
            x = 0
            if n == 2:  # a name and its value share the line as they need, not in fixed columns
                widths[1] = min(fonts[bool(r["cells"][1][2])].measure(r["cells"][1][0]), (w - gap) * 2 // 3)
                widths[0] = w - gap - widths[1]
            for k, (text, colour, bold) in enumerate(r["cells"]):
                right = self.anchors[k] == "r"
                self.create_text(x + widths[k] if right else x, top + px(self.ROW) / 2, text=fit_text(fonts[bool(bold)], text, widths[k]),
                                 anchor="e" if right else "w", fill=colour, font=fonts[bool(bold)])
                x += widths[k] + gap
            if r.get("note"):
                note = self.create_text(0, y - px(6), text=r["note"][0], fill=r["note"][1], font=(FONT, 9), anchor="nw", width=w)
                y = self.bbox(note)[3] + px(9)
                self.coords(f"bg{i}", 0, top, w, y)
            self.create_line(0, top, w, top, fill=BORDER)
            self._spans.append((top, y))
        if round(y) != self.winfo_reqheight():
            self.configure(height=max(y, 1) / UI_SCALE)


class ScrollFrame(tk.Frame):
    """Vertically scrolling container; put content into ``.inner``."""

    def __init__(self, parent: tk.Misc, bg: str = BG):
        super().__init__(parent, bg=bg)
        self.canvas = tk.Canvas(self, bg=bg, highlightthickness=0, bd=0)
        self.vsb = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview, style="Page.Vertical.TScrollbar" if bg == BG else "Vertical.TScrollbar")
        self.inner = tk.Frame(self.canvas, bg=bg)
        self._win = self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
        self.canvas.configure(yscrollcommand=self.vsb.set)
        self.canvas.grid(row=0, column=0, sticky="nsew")
        self.vsb.grid(row=0, column=1, sticky="ns")
        self.rowconfigure(0, weight=1)
        self.columnconfigure(0, weight=1)
        self.inner.bind("<Configure>", lambda _e: self._update())
        self.canvas.bind("<Configure>", lambda e: (self.canvas.itemconfigure(self._win, width=e.width), self._update()))
        self.bind("<Enter>", lambda _e: self.bind_all("<MouseWheel>", self._wheel))
        self.bind("<Leave>", lambda _e: self.unbind_all("<MouseWheel>"))

    def _update(self):
        self.canvas.configure(scrollregion=self.canvas.bbox("all"))
        fits = self.inner.winfo_reqheight() <= self.canvas.winfo_height()
        if fits:
            self.vsb.grid_remove()
            self.canvas.yview_moveto(0)
        else:
            self.vsb.grid()

    def _wheel(self, event):
        if self.inner.winfo_reqheight() > self.canvas.winfo_height():
            self.canvas.yview_scroll(int(-event.delta / 120) * 3, "units")


class _PageSwitcher:
    """Stands in for the old ttk.Notebook: select(0) = Products, select(1) = Settings."""

    def __init__(self, window: "MainWindow"):
        self.window = window

    def select(self, index=None):
        self.window.show_page("settings" if index == 1 else "products")


# ---------------------------------------------------------------- helpers
def parse_ts(value: Any) -> Optional[datetime]:
    try:
        return datetime.strptime(str(value), "%Y-%m-%d %H:%M:%S %z")
    except Exception:
        return None


def strip_html(text: str) -> str:
    return html.unescape(re.sub(r"<[^>]+>", "", str(text or "")))


# ---------------------------------------------------------------- main window
class MainWindow:
    def __init__(self, app, m):
        self.app = app
        self.m = m
        self.page = "products"
        self.detail_pid: Optional[str] = None  # the selected product; the right side of the window shows it
        self._list_index = 0
        self.chart_days = 30
        self._hist_key: Any = None
        self._hist_by_target: dict[str, list[tuple[float, int, str, str]]] = {}
        self._activity_rows: dict[str, dict] = {}
        self._activity_mode = "alerts"
        self._detail_info: Optional[dict] = None
        self._detail_product: Optional[dict] = None
        self._last_activity_refresh = 0.0

    # -- small utilities ---------------------------------------------------
    def t(self, en: str, uk: str) -> str:
        return self.app.t(en, uk)

    def is_uk(self) -> bool:
        return self.m.language_code(self.app.current_settings()) == "uk"

    def when(self, value: Any) -> str:
        dt = parse_ts(value)
        if dt is None:
            return "—"
        dt = dt.astimezone()  # release dates come in UTC
        now = datetime.now().astimezone()
        if dt.date() == now.date():
            return self.t(f"Today {dt:%H:%M}", f"Сьогодні {dt:%H:%M}")
        months = UK_MONTHS if self.is_uk() else EN_MONTHS
        return f"{dt.day} {months[dt.month - 1]} {dt:%H:%M}"

    def price(self, value: Optional[int]) -> str:
        return self.m.fmt_price(int(value)) if value else "—"

    # -- build ---------------------------------------------------------------
    def build(self) -> None:
        app = self.app
        root = app.root
        setup_theme(root)
        root.configure(bg=BG)
        shell = tk.Frame(root, bg=BG)
        shell.pack(fill="both", expand=True)
        shell.columnconfigure(1, weight=1)
        shell.rowconfigure(0, weight=1)
        self._build_sidebar(shell)
        content = tk.Frame(shell, bg=BG)
        content.grid(row=0, column=1, sticky="nsew")
        content.columnconfigure(0, weight=1)
        content.rowconfigure(2, weight=1)
        self._build_unsaved_bar(content)
        self._build_update_bar(content)
        holder = tk.Frame(content, bg=BG)
        holder.grid(row=2, column=0, sticky="nsew")
        holder.rowconfigure(0, weight=1)
        holder.columnconfigure(0, weight=1)
        # Only Products is built now, so the window appears sooner. The other pages are prepared
        # while the window is idle (_warm_step) or built at once if they are opened before that.
        self._holder = holder
        self._page_builders: dict[str, Callable[[tk.Misc], tk.Frame]] = {
            "products": self._build_products,
            "activity": self._build_activity,
            "settings": self._build_settings,
        }
        self.pages: dict[str, tk.Frame] = {}
        self._prepared: dict[str, tk.Frame] = {}  # built in the background, not placed yet
        self._warm_steps: Any = None
        self._last_input = 0.0
        for event in ("<Motion>", "<Button>", "<KeyPress>", "<MouseWheel>"):
            root.bind(event, self._note_input, add="+")
        self._init_settings_vars()
        self._ensure_page("products")
        app.main_notebook = _PageSwitcher(self)
        app.main_canvas = None
        root.bind("<Map>", self._on_map, add="+")
        self.refresh_update_state()
        root.after(4000, self.maybe_popup_update)
        self.show_page("products")

    def _ensure_page(self, name: str) -> None:
        if name not in self.pages:
            self._place_page(name, self._prepared.pop(name, None) or self._page_builders[name](self._holder))

    def _place_page(self, name: str, frame: tk.Frame, behind: bool = False) -> None:
        """Lay a new page out in one go. Redraws of the page area are muted meanwhile: drawing
        every control as it appears takes longer than the layout itself."""
        user32 = ctypes.windll.user32 if os.name == "nt" and self.pages and self.app._window_visible() else None
        area = self._holder.winfo_id() if user32 else 0
        if user32:
            user32.SendMessageW(area, 0x000B, 0, 0)  # WM_SETREDRAW off
        try:
            frame.grid(row=0, column=0, sticky="nsew")
            if behind:
                frame.lower()
            self.pages[name] = frame
            if user32:
                self.app.root.update_idletasks()
        finally:
            if user32:
                user32.SendMessageW(area, 0x000B, 1, 0)
                user32.RedrawWindow(area, None, None, 0x0001 | 0x0004 | 0x0080)  # invalidate, erase, all children

    def _note_input(self, _event=None) -> None:
        self._last_input = time.monotonic()

    def _prepare_pages(self):
        """Generator: one short piece of work per step."""
        for name in ("settings", "activity"):
            if name in self.pages:
                continue
            frame = self._prepared[name] = self._page_builders[name](self._holder)
            yield
            queue_, started = [frame], time.monotonic()
            while queue_ and name in self._prepared:
                widget = queue_.pop()
                try:
                    widget.winfo_id()  # creates the native control now instead of when the page opens
                    queue_.extend(widget.winfo_children())
                except tk.TclError:
                    continue
                if time.monotonic() - started > 0.015:
                    yield
                    started = time.monotonic()
            if name in self._prepared:
                self._place_page(name, self._prepared.pop(name), behind=True)
            yield

    def _warm_step(self) -> None:
        """Prepare the unopened pages while the window is visible and the user is not doing anything."""
        if len(self.pages) == len(self._page_builders) or not self.app._window_visible():
            return  # <Map> starts it again
        if time.monotonic() - self._last_input < 0.7:
            self._debounce("warm", 400, self._warm_step)
            return
        if self._warm_steps is None:
            self._warm_steps = self._prepare_pages()
        try:
            next(self._warm_steps)
        except StopIteration:
            return
        except Exception as e:
            # Not critical: the page is built when it is opened.
            self.m.log(f"Preparing pages in the background stopped: {type(e).__name__}: {e}")
            return
        self._debounce("warm", 15, self._warm_step)

    def show_page(self, name: str) -> None:
        if name not in self._page_builders:
            name = "products"
        self._ensure_page(name)
        self.page = name
        self.pages[name].tkraise()
        for key, item in self.nav_items.items():
            item["set_active"](key == name)
        self._update_unsaved()
        if name == "activity":
            self.refresh_activity()
        elif name == "products":
            self.refresh_products()

    # -- icon rail -------------------------------------------------------------
    def _build_sidebar(self, parent: tk.Misc) -> None:
        rail = tk.Frame(parent, bg=SIDEBAR, width=64)
        rail.grid(row=0, column=0, sticky="ns")
        rail.pack_propagate(False)
        tk.Label(rail, text=icon("tag"), bg=SIDEBAR, fg="#FFFFFF", font=icon_font(15)).pack(pady=(24, 18))
        self.nav_items: dict[str, dict] = {}
        for key, ic, text in (("products", "cart", self.t("Products", "Товари")), ("activity", "bell", self.t("Alerts & activity", "Сповіщення й журнал"))):
            self.nav_items[key] = self._nav_item(rail, key, ic, text, "top")
        self.nav_items["settings"] = self._nav_item(rail, "settings", "settings", self.t("Settings", "Налаштування"), "bottom")
        self.status_dot = tk.Canvas(rail, width=44, height=30, bg=SIDEBAR, highlightthickness=0)
        self.status_dot.pack(side="bottom")
        Tooltip(self.status_dot, self._status_summary)
        self.monitor_title_var = tk.StringVar(value="")
        self.next_line_var = tk.StringVar(value="")
        self.last_line_var = tk.StringVar(value="")

    def _nav_item(self, parent, key, ic, text, side) -> dict:
        tile = tk.Canvas(parent, width=44, height=44, bg=SIDEBAR, highlightthickness=0, cursor="hand2", takefocus=1)
        tile.pack(side=side, pady=(4, 4) if side == "top" else (4, 14))
        Tooltip(tile, text)
        state = {"active": False, "hover": False, "focus": False}

        def paint() -> None:
            tile.delete("all")
            colour = SIDEBAR_ACTIVE if state["active"] else (SIDEBAR_HOVER if state["hover"] or state["focus"] else "")
            if colour:
                img = tile_image(colour, SIDEBAR)
                if img is not None:
                    tile.create_image(0, 0, image=img, anchor="nw")
                else:
                    _rounded_rect(tile, 0, 0, px(44), px(44), px(8), fill=colour)
            if state["focus"]:
                tile.create_line(px(14), px(38), px(30), px(38), fill="#FFFFFF", width=px(2))
            tile.create_text(px(22), px(22), text=icon(ic), fill="#FFFFFF" if state["active"] or state["hover"] else SIDEBAR_TEXT, font=icon_font(14))

        def change(name: str, value: bool) -> None:
            state[name] = value
            paint()

        def open_page(_event=None) -> str:
            self.show_page(key)
            return "break"

        for event in ("<Button-1>", "<Return>", "<space>"):
            tile.bind(event, open_page, add="+")
        for event, name, value in (("<Enter>", "hover", True), ("<Leave>", "hover", False), ("<FocusIn>", "focus", True), ("<FocusOut>", "focus", False)):
            tile.bind(event, lambda _e, n=name, v=value: change(n, v), add="+")
        paint()
        return {"set_active": lambda active: change("active", active)}

    def _status_summary(self) -> str:
        lines = [self.monitor_title_var.get(), str(self.app.status_var.get()), self.next_line_var.get(), self.last_line_var.get()]
        return "\n".join(dict.fromkeys(x for x in lines if x))

    def _update_status_card(self) -> None:
        """Monitoring state: the dot on the rail, its tooltip and the line above the product list."""
        app = self.app
        status = str(app.status_var.get() if app.status_var is not None else "")
        products = [p for p in app.products_data if p.get("enabled", True)]
        checking = status.lower().startswith(("checking", "перевір", "queued", "у черзі", "stopping", "зупиняю"))
        failed = status.lower().startswith(("error", "помилка"))
        nxt = str(app.next_var.get() if app.next_var is not None else "—")
        self.next_line_var.set(self.t(f"Next check in {nxt}", f"Наступна перевірка через {nxt}") if nxt not in ("", "—") else self.t("Next check: not scheduled", "Наступна перевірка: не заплановано"))
        last = str(app.last_var.get() if app.last_var is not None else "—")
        self.last_line_var.set(self.t(f"Last success: {self.when(last)}", f"Останній успіх: {self.when(last)}"))
        soon = self.t(f"Next check in {nxt}", f"Перевірка через {nxt}") if nxt not in ("", "—") else ""
        if checking:
            title, colour, line, fg = self.t("Checking prices…", "Перевірка цін…"), WARN_DOT, status, ACCENT
        elif products and failed:
            title, colour = self.t("Last check failed", "Остання перевірка невдала"), WARN_DOT
            line, fg = title, WARN_DOT
        elif products:
            title, colour, line, fg = self.t("Monitoring is on", "Моніторинг увімкнено"), "#4CC38A", soon, MUTED
        else:
            title, colour, line, fg = self.t("Nothing to monitor", "Немає товарів для перевірки"), SIDEBAR_TEXT, "", MUTED
        self.monitor_title_var.set(title)
        try:
            self.status_dot.delete("all")
            img = dot_image(colour, SIDEBAR)
            if img is not None:
                self.status_dot.create_image(px(22), px(15), image=img)
            else:
                self.status_dot.create_oval(px(17), px(10), px(27), px(20), fill=colour, outline=colour)
            self.list_status.configure(text=fit_text(font_of(self.list_status, 9), line, max(px(120), self._status_room())), fg=fg)
            if checking != self._checking:
                self._checking = checking
                self.btn_check.configure(text=f"{icon('stop')}  " + self.t("Stop", "Зупинити") if checking else f"{icon('refresh')}  " + self.t("Check all", "Перевірити все"),
                                         command=app.request_stop_check if checking else app.request_check)
        except tk.TclError:
            pass

    # -- unsaved changes bar -------------------------------------------------
    def _build_unsaved_bar(self, parent: tk.Misc) -> None:
        app = self.app
        bar = tk.Frame(parent, bg=WARN_SOFT, padx=28, pady=8)
        self.unsaved_bar = bar
        label(bar, self.t("You have unsaved changes. They take effect after saving.", "Є незбережені зміни. Вони почнуть діяти після збереження."),
              bg=WARN_SOFT, fg="#7C2D12", size=10, weight="bold").pack(side="left")
        ttk.Button(bar, text=self.t("Save changes", "Зберегти зміни"), style="Accent.TButton", command=app.ui_save).pack(side="right")
        ttk.Button(bar, text=self.t("Save & check now", "Зберегти й перевірити"), command=lambda: app.ui_save(check_now=True)).pack(side="right", padx=(0, 8))
        app.save_status_var.trace_add("write", lambda *_: self._update_unsaved())
        self._update_unsaved()

    def _update_unsaved(self) -> None:
        dirty = str(self.app.save_status_var.get()) in {"Unsaved changes", "Незбережені зміни"}
        if dirty and self.page != "settings":
            self.unsaved_bar.grid(row=0, column=0, sticky="ew")
        else:
            self.unsaved_bar.grid_remove()
        if hasattr(self, "save_state_label"):
            self.save_state_label.configure(fg=WARN if dirty else GOOD)

    # -- page header -----------------------------------------------------------
    def _page(self, parent: tk.Misc) -> tk.Frame:
        return tk.Frame(parent, bg=BG, padx=28, pady=22)

    def _header(self, page: tk.Frame, title: str, subtitle: str = "") -> tk.Frame:
        head = tk.Frame(page, bg=BG)
        head.pack(fill="x")
        left = tk.Frame(head, bg=BG)
        left.pack(side="left", fill="x", expand=True)
        label(left, title, bg=BG, size=20, weight="bold", font=DISPLAY).pack(anchor="w")
        if subtitle:
            label(left, subtitle, bg=BG, fg=MUTED, size=10).pack(anchor="w", pady=(2, 0))
        actions = tk.Frame(head, bg=BG)
        actions.pack(side="right", anchor="s")
        return actions

    # ================================================================ PRODUCTS
    def _build_products(self, parent: tk.Misc) -> tk.Frame:
        page = tk.Frame(parent, bg=SURFACE)
        page.rowconfigure(0, weight=1)
        page.columnconfigure(2, weight=1)
        self.list_panel = tk.Frame(page, bg=BG, width=360)
        self.list_panel.grid(row=0, column=0, sticky="ns")
        self.list_panel.pack_propagate(False)
        tk.Frame(page, bg=BORDER, width=1).grid(row=0, column=1, sticky="ns")
        self._build_list(self.list_panel)
        self._build_details(page).grid(row=0, column=2, sticky="nsew")
        page.bind("<Configure>", lambda e: self._size_list(e.width))
        # The window's size is already known: arrange for it now instead of a second time after the first layout.
        width, height = getattr(self.app, "_normal_fixed_size", (0, 0))
        if width:
            left = self._size_list(width - px(64))
            self._layout_details(width - px(64) - left - 1 - self.details_scroll.vsb.winfo_reqwidth(), height)
        for var in (self.app.status_var, self.app.next_var, self.app.last_var):
            var.trace_add("write", lambda *_: self._update_status_card())
        self._update_status_card()
        page.after_idle(self._update_error_banner)
        return page

    def _size_list(self, page_width: int) -> int:
        width = min(max(px(326), int(page_width * 0.29)), px(400))
        if width != self.list_panel.winfo_reqwidth():
            self.list_panel.configure(width=width / UI_SCALE)
        return width

    def _build_list(self, panel: tk.Misc) -> None:
        app = self.app
        head = tk.Frame(panel, bg=BG)
        head.pack(fill="x", padx=20, pady=(20, 12))
        title = label(head, self.t("Products", "Товари"), bg=BG, size=15, weight="bold", font=DISPLAY)
        title.pack(side="left")
        more = tk.Label(head, text=icon("more"), bg=BG, fg=MUTED, font=icon_font(12), cursor="hand2", takefocus=1, padx=6, pady=4)
        more.pack(side="right", padx=(8, 0))
        more.bind("<Enter>", lambda _e: more.configure(bg=PRESSED, fg=TEXT))
        more.bind("<Leave>", lambda _e: more.configure(bg=BG, fg=MUTED))
        for event in ("<Button-1>", "<Return>", "<space>"):
            more.bind(event, lambda _e: self._popup(self._list_menu(more), more), add="+")
        Tooltip(more, self.t("Import, export and more", "Імпорт, експорт та інше"), side="below")
        self.list_status = label(head, bg=BG, fg=MUTED, size=9)
        self.list_status.pack(side="right")
        self._status_room = lambda: self.list_panel.winfo_width() - title.winfo_reqwidth() - more.winfo_reqwidth() - px(64)

        app.filter_changed_var = tk.BooleanVar(value=False)
        app.filter_errors_var = tk.BooleanVar(value=False)
        app.all_folders_label = self.t("All folders", "Усі папки")
        app.product_folder_var = tk.StringVar(value=app.all_folders_label)
        app.product_folder_combo = None
        app.product_search_var = tk.StringVar(value="")
        self.filter_var = tk.StringVar(value="all")
        search = IconEntry(panel, "search", app.product_search_var)
        search.pack(fill="x", padx=20, pady=(0, 12))
        app._bind_entry_edit_actions(search.entry)
        search.entry.bind("<Escape>", lambda _e: (app.product_search_var.set(""), "break")[1])
        search.entry.bind("<Down>", lambda _e: (self.product_list.focus(), "break")[1])
        self.search_box = search
        self.filter_btn = tk.Label(search, text=icon("filter"), bg=SURFACE, fg=MUTED, font=icon_font(11), cursor="hand2", takefocus=1, padx=6, pady=3)
        self.filter_btn.pack(side="right")
        for event in ("<Button-1>", "<Return>", "<space>"):
            self.filter_btn.bind(event, lambda _e: self._popup(self._filter_menu(), self.filter_btn), add="+")
        Tooltip(self.filter_btn, self.t("Filter the list", "Фільтр списку"), side="below")
        app.product_search_var.trace_add("write", lambda *_: self._debounce("search", 250, app.refresh_targets_tree))
        app.product_folder_var.trace_add("write", lambda *_: app.refresh_targets_tree())

        # Shown only while a filter is on.
        self.filter_bar = tk.Frame(panel, bg=ACCENT_SOFT, padx=20, pady=6)
        self.filter_text = label(self.filter_bar, bg=ACCENT_SOFT, fg=ACCENT_PRESSED, size=9, weight="bold")
        self.filter_text.pack(side="left")
        clear = label(self.filter_bar, self.t("Show all", "Показати всі"), bg=ACCENT_SOFT, fg=ACCENT_PRESSED, size=9, cursor="hand2")
        clear.configure(font=(FONT, 9, "underline"))
        clear.pack(side="right")
        clear.bind("<Button-1>", lambda _e: self._clear_filter())

        self.list_line = tk.Frame(panel, bg=BORDER, height=1)
        self.list_line.pack(fill="x")

        foot = tk.Frame(panel, bg=BG)
        foot.pack(side="bottom", fill="x", padx=20, pady=(16, 20))
        tk.Frame(panel, bg=BORDER, height=1).pack(side="bottom", fill="x")
        app.new_target_url_var = tk.StringVar(value="")
        paste = IconEntry(foot, "link", app.new_target_url_var, self.t("Paste a product link", "Встав посилання на товар"))
        paste.pack(fill="x", pady=(0, 10))
        app._bind_entry_edit_actions(paste.entry)
        paste.entry.bind("<Return>", lambda _e: app.ui_add_target(), add="+")
        app.product_url_entry = paste.entry
        self._checking: Optional[bool] = None
        self.btn_check = ttk.Button(foot, width=0)
        self.btn_check.pack(side="right", padx=(10, 0))
        ttk.Button(foot, text=f"{icon('add')}  " + self.t("Add product", "Додати"), style="Accent.TButton", width=0, command=app.ui_add_target).pack(side="left", fill="x", expand=True)

        self.product_list = ProductList(panel)
        self.product_list.pack(fill="both", expand=True)
        self.product_list.canvas.bind("<Button-3>", app.show_target_actions_menu)
        self.product_list.bind("<<TreeviewSelect>>", self._on_select)
        app.targets_tree = self.product_list

    # Menus.
    def _popup(self, menu: tk.Menu, widget: tk.Misc) -> str:
        try:
            menu.tk_popup(widget.winfo_rootx(), widget.winfo_rooty() + widget.winfo_height() + px(4))
        finally:
            menu.grab_release()
        return "break"

    def _list_menu(self, parent: tk.Misc) -> tk.Menu:
        app, menu = self.app, tk.Menu(parent, tearoff=0)
        menu.add_command(label=self.t("Check all now", "Перевірити все"), command=app.request_check)
        menu.add_command(label=self.t("Stop check", "Зупинити перевірку"), command=app.request_stop_check)
        menu.add_separator()
        menu.add_command(label=self.t("Import products from CSV…", "Імпорт товарів із CSV…"), command=app.ui_import_products_csv)
        menu.add_command(label=self.t("Export products to CSV…", "Експорт товарів у CSV…"), command=app.ui_export_products_csv)
        menu.add_separator()
        menu.add_command(label=self.t("Quit Price Monitor", "Вийти з Price Monitor"), command=app.on_exit)
        return menu

    def _filter_names(self) -> dict[str, str]:
        return {"all": self.t("All products", "Усі товари"), "changed": self.t("Changed in 24 hours", "Зміни за 24 години"), "errors": self.t("Needs attention", "Потребують уваги")}

    def _folders(self) -> list[str]:
        return sorted({str(p.get("folder") or "").strip() for p in self.app.products_data} - {""})

    def _filter_menu(self) -> tk.Menu:
        app, menu = self.app, tk.Menu(self.filter_btn, tearoff=0)
        for key, text in self._filter_names().items():
            menu.add_radiobutton(label=text, value=key, variable=self.filter_var, command=lambda k=key: self._on_filter(k))
        folders = self._folders()
        if folders:
            menu.add_separator()
            for name in (app.all_folders_label, *folders):
                menu.add_radiobutton(label=name, value=name, variable=app.product_folder_var)
        return menu

    def _on_filter(self, key: str) -> None:
        self.filter_var.set(key)
        self.app.filter_changed_var.set(key == "changed")
        self.app.filter_errors_var.set(key == "errors")
        self.app.refresh_targets_tree()

    def _clear_filter(self) -> None:
        self.app.product_folder_var.set(self.app.all_folders_label)
        self._on_filter("all")

    def _update_filter_bar(self) -> None:
        active = [self._filter_names()[self.filter_var.get()]] if self.filter_var.get() != "all" else []
        if self.app.product_folder_var.get() != self.app.all_folders_label:
            active.append(self.app.product_folder_var.get())
        self.filter_btn.configure(fg=ACCENT if active else MUTED)
        if active:
            self.filter_text.configure(text=fit_text(font_of(self.filter_text, 9, "bold"), " · ".join(active), px(210)))
            self.filter_bar.pack(fill="x", before=self.list_line)
        else:
            self.filter_bar.pack_forget()

    def _update_error_banner(self) -> None:
        err = str(self.app.last_error_var.get() if self.app.last_error_var is not None else "—").strip()
        when = str(self.app.last_error_time_var.get() if self.app.last_error_time_var is not None else "")
        if err and err != "—":
            self.error_text_var.set(self.t(f"The last check had a problem ({self.when(when)}): {err}", f"Під час останньої перевірки сталася помилка ({self.when(when)}): {err}"))
            self.error_banner.pack(fill="x", before=self.details_scroll)
        else:
            self.error_banner.pack_forget()

    def _on_select(self, _event=None) -> None:
        sel = self.product_list.selection()
        if sel and sel[0] != self.detail_pid:
            self.detail_pid = sel[0]
            self._list_index = max(0, self.product_list.index(sel[0]))
            self.refresh_details()
            self.details_scroll.canvas.yview_moveto(0)

    def _product(self, pid: Optional[str]) -> Optional[dict]:
        for p in self.app.products_data:
            if str(p.get("id")) == str(pid):
                return p
        return None

    # -- product data ----------------------------------------------------------
    def forget_cached_data(self) -> None:
        """Called after a restore: the files on disk are different ones now."""
        self.__dict__.pop("_hist_files", None)
        self.__dict__.pop("_notif_cache", None)
        self._hist_by_target.clear()

    def _history(self) -> dict[str, list[tuple[float, int, str, str]]]:
        """Rank-1 price history per target, read incrementally (only lines appended since last time)."""
        m = self.m
        files = self.__dict__.setdefault("_hist_files", {})
        by = self._hist_by_target
        touched = False
        for path in (m.HISTORY_FILE, m.APP_DIR / "history_v3.csv"):
            key = str(path)
            try:
                size = path.stat().st_size
            except OSError:
                size = 0
            info = files.get(key)
            if info is None or size < info["offset"]:
                if info is not None:  # file was replaced/truncated (e.g. restore): rebuild everything
                    files.clear()
                    by.clear()
                    return self._history()
                info = files[key] = {"offset": 0, "cols": None}
            if size == info["offset"]:
                continue
            try:
                with path.open("rb") as f:
                    f.seek(info["offset"])
                    chunk = f.read(size - info["offset"])
            except OSError:
                continue
            end = chunk.rfind(b"\n")
            if end < 0:
                continue
            info["offset"] += end + 1
            text = chunk[:end + 1].decode("utf-8-sig" if info["cols"] is None else "utf-8", errors="replace")
            for row in csv.reader(text.splitlines(), delimiter=";"):
                if info["cols"] is None:
                    info["cols"] = {name: i for i, name in enumerate(row)}
                    continue
                c = info["cols"]
                try:
                    if int(row[c["rank"]]) != 1:
                        continue
                    price = int(float(row[c["price_uah"]]))
                    dt = parse_ts(row[c["timestamp"]])
                except Exception:
                    continue
                if price <= 0 or dt is None:
                    continue
                by.setdefault(row[c["target_id"]], []).append((dt.timestamp(), price, row[c["source"]], m.csv_unsafe(row[c["shop"]])))
                touched = True
        if touched:
            for series in by.values():
                series.sort(key=lambda x: x[0])
        return by

    def _notifications(self, limit: int = 400) -> list[dict]:
        """Last ``limit`` notification records, read from the end of the file and cached until it changes."""
        path = self.m.NOTIFICATION_HISTORY_FILE
        try:
            st = path.stat()
            sig = (st.st_size, st.st_mtime_ns)
        except OSError:
            return []
        cache = self.__dict__.get("_notif_cache")
        if cache and cache[0] == sig and cache[1] >= limit:
            return cache[2][-limit:]
        try:
            with path.open("rb") as f:
                f.seek(max(0, st.st_size - 1_500_000))
                data = f.read()
        except OSError:
            return []
        lines = data.decode("utf-8", errors="replace").splitlines()
        if st.st_size > 1_500_000 and lines:
            lines = lines[1:]
        rows = []
        for line in lines[-limit:]:
            try:
                obj = json.loads(line)
                if isinstance(obj, dict):
                    rows.append(obj)
            except Exception:
                pass
        self._notif_cache = (sig, limit, rows)
        return rows

    def _change_24h(self, targets: list[dict], current: Optional[int]) -> Optional[tuple[int, float]]:
        if not current:
            return None
        by = self._history()
        cutoff = time.time() - 86400
        refs = []
        for t in targets:
            series = by.get(str(t.get("id"))) or []
            if not series:
                continue
            idx = bisect.bisect_right([x[0] for x in series], cutoff) - 1
            if idx >= 0:
                refs.append(series[idx][1])
        if not refs:
            return None
        ref = min(refs)
        delta = current - ref
        return delta, (delta / ref * 100.0) if ref else 0.0

    def product_info(self, p: dict, state: dict) -> dict:
        app, m = self.app, self.m
        tstates = state.get("targets") if isinstance(state.get("targets"), dict) else {}
        pstates = state.get("products") if isinstance(state.get("products"), dict) else {}
        pstate = pstates.get(str(p.get("id")), {}) if isinstance(pstates, dict) else {}
        targets = app._product_targets(str(p.get("id")))
        offers_by: dict[str, list] = {}
        sources = []
        errors = []
        pending = False
        last_ok: Optional[datetime] = None
        for t in targets:
            ts = tstates.get(str(t.get("id")), {}) if isinstance(tstates, dict) else {}
            ts = ts if isinstance(ts, dict) else {}
            offers = app._load_target_old(ts, str(t.get("source", "")))
            if offers and t.get("enabled", True):  # a source that is off keeps old prices; they are not current
                offers_by[str(t.get("id"))] = offers
            err = str(ts.get("last_error") or "")
            health = str(ts.get("health") or "")
            ok_at = parse_ts(ts.get("last_success"))
            if ok_at and (last_ok is None or ok_at > last_ok):
                last_ok = ok_at
            if health == "Pending confirmation" and t.get("enabled", True):
                pending = True
            if (err or health == "Error") and t.get("enabled", True):
                errors.append(m.source_label(str(t.get("source", ""))))
            sources.append({"target": t, "state": ts, "offers": offers, "error": err if (err or health == "Error") else "", "ok_at": ok_at})
        combined = m.combine_offers(offers_by, 200) if offers_by else []
        best = combined[0] if combined else None
        current = best.price if best else None
        if not p.get("enabled", True):
            health = "paused"
        elif not any(t.get("enabled", True) for t in targets):
            health = "nosource"
        elif errors:
            health = "error"
        elif pending:
            health = "pending"
        elif best:
            health = "ok"
        else:
            health = "none"
        last_check = parse_ts(pstate.get("last_check")) if isinstance(pstate, dict) else None
        return {
            "targets": targets, "sources": sources, "combined": combined, "best": best, "current": current,
            "health": health, "errors": errors, "last_check": last_check or last_ok,
            "change": self._change_24h([t for t in targets if t.get("enabled", True)], current),
            "historical_low": int(pstate.get("historical_low") or 0) if isinstance(pstate, dict) else 0,
            "last_change": parse_ts(pstate.get("last_change_time")) if isinstance(pstate, dict) else None,
        }

    def change_text(self, change: Optional[tuple[int, float]]) -> str:
        if change is None:
            return "—"
        delta, pct = change
        if delta == 0:
            return self.t("No change", "Без змін")
        arrow = "▼" if delta < 0 else "▲"
        pct_txt = f"{abs(pct):.1f}%".replace(".", "," if self.is_uk() else ".")
        return f"{arrow} {self.m.fmt_price(abs(delta))}  ({'−' if delta < 0 else '+'}{pct_txt})"

    def status_text(self, info: dict) -> str:
        """Why a product has no fresh price, or "" when everything is fine."""
        h = info["health"]
        if h == "paused":
            return self.t("Paused", "Призупинено")
        if h == "error":
            return self.t(f"Problem: {', '.join(info['errors'])}", f"Проблема: {', '.join(info['errors'])}")
        if h == "pending":
            return self.t("Confirming a change", "Підтвердження зміни")
        if h == "nosource":
            return self.t("No active sources", "Немає активних джерел")
        return "" if h == "ok" else self.t("Waiting for first check", "Очікує першої перевірки")

    def _list_row(self, p: dict, info: dict) -> dict:
        best, change, status = info["best"], info["change"], self.status_text(info)
        paused = info["health"] == "paused"
        where = f"{best.shop}, {self.m.source_label(best.source)}" if best else ""
        sub = status if status else where
        if not p.get("notify", True):
            sub += self.t(" · alerts off", " · без сповіщень")
        moved = bool(change and change[0]) and not paused
        return {"id": p["id"], "name": p["name"], "price": self.price(info["current"]), "sub": sub,
                "change": "" if paused or change is None else self.change_text(change).replace("  ", " "),
                "name_fg": MUTED if paused else TEXT, "price_fg": MUTED if paused or not best else TEXT,
                "sub_fg": WARN_DOT if info["health"] == "error" else MUTED,
                "change_fg": (BAD if change[0] < 0 else GOOD) if moved else MUTED}

    # -- products list ---------------------------------------------------------
    def _debounce(self, key: str, ms: int, fn: Callable) -> None:
        jobs = self.__dict__.setdefault("_jobs", {})
        if jobs.get(key):
            try:
                self.app.root.after_cancel(jobs[key])
            except Exception:
                pass
        jobs[key] = self.app.root.after(ms, fn)

    def log_visible(self) -> bool:
        return self.page == "activity" and self._activity_mode == "log"

    def _on_map(self, event=None) -> None:
        if event is not None and event.widget is not self.app.root:
            return  # also delivered for every control inside the window
        if getattr(self, "_stale", False):
            self._debounce("stale", 50, self.app.refresh_targets_tree)
        if len(self.pages) < len(self._page_builders):
            self._debounce("warm", 1200, self._warm_step)

    def refresh_products(self) -> None:
        app, m = self.app, self.m
        tree = app.targets_tree
        if tree is None:
            return
        if not app._window_visible():
            # Nobody is looking (tray mode): skip the rebuild and redo it when the window is shown.
            self._stale = True
            return
        self._stale = False
        search = str(app.product_search_var.get()).strip().lower()
        all_folders = app.all_folders_label
        folder_filter = str(app.product_folder_var.get() or all_folders)
        if folder_filter != all_folders and folder_filter not in self._folders():
            app.product_folder_var.set(all_folders)  # the last product left that folder; refreshes again
            return
        only_changed = bool(app.filter_changed_var.get())
        errors_only = bool(app.filter_errors_var.get())
        state = m.load_state()
        rows, infos = [], {}
        for raw in app.products_data:
            p = m.normalize_product(raw)
            info = infos[p["id"]] = self.product_info(p, state)
            src_names = " ".join(m.source_label(str(t.get("source", ""))) for t in info["targets"])
            hay = " ".join([p["name"], p.get("folder", ""), " ".join(p.get("tags", [])), src_names]).lower()
            if search and search not in hay:
                continue
            if folder_filter != all_folders and p.get("folder", "") != folder_filter:
                continue
            if only_changed:
                lc = info["last_change"]
                if lc is None or (datetime.now().astimezone() - lc).total_seconds() > 86400:
                    continue
            if errors_only and info["health"] != "error":
                continue
            rows.append(self._list_row(p, info))
        # One product is always selected: the same one as before, or its neighbour if it was removed.
        previous = self.detail_pid
        if previous not in infos:
            ids = [r["id"] for r in rows] or list(infos)
            self.detail_pid = ids[min(self._list_index, len(ids) - 1)] if ids else None
        tree.set_rows(rows, self.detail_pid or "", self.t("No products yet.", "Товарів поки немає.") if not infos else
                      self.t("No products match the search or filter.", "Жоден товар не відповідає пошуку чи фільтру."))
        self._list_index = max(0, tree.index(self.detail_pid or ""))
        n = len(infos)
        self.search_box.hint.configure(text=self.t(f"Search {n} product{'' if n == 1 else 's'}", f"Пошук (товарів: {n})") if n else self.t("Search", "Пошук"))
        self._update_filter_bar()
        self._update_status_card()
        self.refresh_details(infos.get(self.detail_pid or ""))
        if self.detail_pid != previous:
            self.details_scroll.canvas.yview_moveto(0)
        if self.page == "activity":
            self.refresh_activity()

    # ================================================================ DETAILS
    def _build_details(self, parent: tk.Misc) -> tk.Frame:
        """Right side of the Products page: everything about the selected product."""
        app = self.app
        outer = tk.Frame(parent, bg=SURFACE)
        # Shown only while the last cycle had an error.
        self.error_banner = tk.Frame(outer, bg=WARN_SOFT, padx=34, pady=8)
        self.error_text_var = tk.StringVar(value="")
        self.error_label = label(self.error_banner, textvariable=self.error_text_var, bg=WARN_SOFT, fg=WARN_DOT, size=10, wrap=560)
        ttk.Button(self.error_banner, text=self.t("Open log", "Відкрити журнал"), command=lambda: self.show_activity("log")).pack(side="right", padx=(12, 0))
        self.error_label.pack(side="left", fill="x", expand=True)
        app.last_error_var.trace_add("write", lambda *_: self._update_error_banner())
        app.last_error_time_var.trace_add("write", lambda *_: self._update_error_banner())

        sf = self.details_scroll = ScrollFrame(outer, bg=SURFACE)
        sf.pack(fill="both", expand=True)
        page = self.d_page = tk.Frame(sf.inner, bg=SURFACE)
        page.pack(fill="both", expand=True, padx=34, pady=(24, 28))
        page.columnconfigure(0, weight=1)

        head = tk.Frame(page, bg=SURFACE)
        head.grid(row=0, column=0, sticky="ew")
        head.columnconfigure(0, weight=1)
        self.d_title = label(head, size=18, weight="bold", font=DISPLAY)
        self.d_title.grid(row=0, column=0, sticky="ew")
        self.d_sub = label(head, fg=MUTED, size=10)
        self.d_sub.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(2, 0))
        self.d_actions = acts = tk.Frame(head, bg=SURFACE)
        acts.grid(row=0, column=1, sticky="ne", padx=(16, 0), pady=(2, 0))
        check = ttk.Button(acts, text=icon("refresh"), width=2, command=app.ui_check_selected_product)
        check.pack(side="left")
        Tooltip(check, self.t("Check this product now", "Перевірити цей товар зараз"), side="below")
        ttk.Button(acts, text=self.t("Edit", "Редагувати"), width=0, command=app.ui_edit_product).pack(side="left", padx=(8, 0))
        more = ttk.Button(acts, text=icon("more"), width=2)
        more.configure(command=lambda: self._popup(app.product_menu(more), more))
        more.pack(side="left", padx=(8, 0))
        Tooltip(more, self.t("More actions", "Інші дії"), side="below")
        self.d_open = ttk.Button(acts, style="Accent.TButton", command=self._open_best)
        self.d_open.pack(side="left", padx=(8, 0))

        self.d_paused = tk.Frame(page, bg=BG, padx=14, pady=8)
        label(self.d_paused, self.t("Checks are paused for this product.", "Перевірки цього товару призупинено."), bg=BG, size=10).pack(side="left")
        ttk.Button(self.d_paused, text=self.t("Resume", "Відновити"), command=app.ui_toggle_target).pack(side="right")

        # Price, target, lowest ever.
        strip = self.d_strip = tk.Frame(page, bg=SURFACE)
        strip.grid(row=2, column=0, sticky="ew", pady=(20, 0))
        strip.columnconfigure(3, weight=1)
        self.d_vars: dict[str, tk.StringVar] = {k: tk.StringVar(value="") for k in ("best", "change", "change_sub", "low", "low_sub", "target", "target_sub")}
        main = tk.Frame(strip, bg=SURFACE)
        main.grid(row=0, column=0, sticky="sw")
        self.d_price = label(main, textvariable=self.d_vars["best"], size=34, weight="bold", font=DISPLAY)
        self.d_price.pack(anchor="w")
        line = tk.Frame(main, bg=SURFACE)
        line.pack(anchor="w")
        self.d_change_label = label(line, textvariable=self.d_vars["change"], size=10)
        self.d_change_label.pack(side="left")
        label(line, textvariable=self.d_vars["change_sub"], fg=MUTED, size=10).pack(side="left")
        for col, title, key in ((1, self.t("Your target", "Твоя ціль"), "target"), (2, self.t("Lowest ever seen", "Найнижча за весь час"), "low")):
            box = tk.Frame(strip, bg=SURFACE)
            box.grid(row=0, column=col, sticky="sw", padx=(40, 0))
            label(box, title, fg=MUTED, size=9).pack(anchor="w")
            label(box, textvariable=self.d_vars[key], size=15, weight="bold").pack(anchor="w")
            sub = label(box, textvariable=self.d_vars[key + "_sub"], fg=MUTED, size=9)
            sub.pack(anchor="w")
            if key == "target":
                self.d_target_sub = sub
                sub.bind("<Button-1>", lambda _e: app.ui_edit_product() if not self._target_price() else None)
        self.d_period = Tabs(strip, [("7", self.t("7 days", "7 днів")), ("30", self.t("30 days", "30 днів")), ("0", self.t("All", "Усе"))], self._on_period, value="30")

        self.d_note = tk.StringVar(value="")
        self.d_note_label = label(page, textvariable=self.d_note, fg=MUTED, size=9)
        self.d_chart = tk.Canvas(page, bg=SURFACE, height=250, width=10, highlightthickness=0)
        self.d_chart.grid(row=4, column=0, sticky="ew", pady=(14, 0))
        self.d_chart.bind("<Configure>", lambda _e: self._debounce("chart", 60, self._draw_chart))
        self.d_chart.bind("<Motion>", self._chart_hover)
        self.d_chart.bind("<Leave>", lambda _e: self._chart_hover(None))

        body = self.d_body = tk.Frame(page, bg=SURFACE)
        body.grid(row=5, column=0, sticky="ew", pady=(18, 0))
        self.d_left, self.d_right = tk.Frame(body, bg=SURFACE), tk.Frame(body, bg=SURFACE)
        self._section(self.d_left, self.t("Cheapest offers", "Найдешевші пропозиції"))
        self.d_offers = RowTable(self.d_left, "llrr")
        self.d_offers.pack(fill="x")
        self.d_all_offers = label(self.d_left, fg=ACCENT, size=10, weight="bold", cursor="hand2")
        self.d_all_offers.bind("<Button-1>", lambda _e: self._toggle_offers())
        self._offers_open = False
        self._section(self.d_right, self.t("Alerts for this product", "Сповіщення для товару"))
        self.d_rules = RowTable(self.d_right, "lr")
        self.d_rules.pack(fill="x")
        self._section(self.d_right, self.t("Where prices come from", "Звідки беруться ціни"), self.t("Manage", "Керувати"), app.ui_manage_sources, top=20)
        self.d_sources = RowTable(self.d_right, "lr")
        self.d_sources.pack(fill="x")
        self._detail_width = 0
        sf.canvas.bind("<Configure>", lambda e: self._layout_details(e.width, e.height), add="+")

        # Shown instead while there are no products.
        self.d_empty = tk.Frame(outer, bg=SURFACE)
        label(self.d_empty, self.t("Track your first product", "Додай перший товар"), size=18, weight="bold", font=DISPLAY).pack()
        label(self.d_empty, self.t("Paste a product link from Hotline.ua or E-Katalog on the left and press Enter.\nPrice Monitor then checks it automatically and tells you when the price changes.",
                                   "Встав ліворуч посилання на товар з Hotline.ua або E-Katalog і натисни Enter.\nДалі програма перевіряє ціну сама й повідомляє про зміни."),
              fg=MUTED, size=10, justify="center").pack(pady=(8, 16))
        ttk.Button(self.d_empty, text=self.t("Import products from CSV…", "Імпорт товарів із CSV…"), command=app.ui_import_products_csv).pack()
        return outer

    def _section(self, parent: tk.Misc, text: str, action: str = "", command: Optional[Callable] = None, top: int = 0) -> None:
        row = tk.Frame(parent, bg=SURFACE)
        row.pack(fill="x", pady=(top, 8))
        label(row, text, size=11, weight="bold").pack(side="left")
        if command is not None:
            link = label(row, action, fg=ACCENT, size=10, weight="bold", cursor="hand2")
            link.pack(side="right")
            link.bind("<Button-1>", lambda _e: command())

    def _layout_details(self, width: int, height: int) -> None:
        """Arrange the right side for its size: everything beside each other when there is room."""
        chart_h = min(max(px(210), height - px(470)), px(400))
        if chart_h != self.d_chart.winfo_reqheight():
            self.d_chart.configure(height=chart_h / UI_SCALE)
        if width == self._detail_width:
            return
        self._detail_width = width
        inner = width - px(68)
        self.error_label.configure(wraplength=max(px(200), inner - px(150)) / UI_SCALE)
        self.d_price.configure(font=(DISPLAY, 34 if width >= px(760) else 27, "bold"))
        self._fit_header()
        self._place_period()
        two = inner >= px(640)
        self.d_body.columnconfigure(0, weight=3 if two else 1, uniform="body" if two else "")
        self.d_body.columnconfigure(1, weight=2 if two else 0, uniform="body" if two else "")
        self.d_left.grid(row=0, column=0, sticky="new")
        self.d_right.grid(row=0 if two else 1, column=1 if two else 0, sticky="new", padx=(36 if two else 0, 0), pady=(0 if two else 22, 0))

    def _fit_header(self) -> None:
        room = self._detail_width - px(68) - px(16) - self.d_actions.winfo_reqwidth()
        if self._detail_width:
            self.d_title.configure(wraplength=max(px(180), room) / UI_SCALE)
            self.d_sub.configure(wraplength=(self._detail_width - px(68)) / UI_SCALE)

    def _place_period(self) -> None:
        """Period tabs: at the end of the price line, or under it when the line is full."""
        if not self._detail_width:
            return
        used = sum(w.winfo_reqwidth() for w in self.d_strip.winfo_children() if w is not self.d_period) + px(80)
        beside = used + self.d_period.winfo_reqwidth() + px(30) <= self._detail_width - px(68)
        self.d_period.grid(row=0 if beside else 1, column=3 if beside else 0, columnspan=1 if beside else 4, sticky="se" if beside else "w", pady=(0 if beside else 12, 0))

    def show_details(self, pid: str) -> None:
        self.show_page("products")
        self.product_list.selection_set(str(pid))
        self.product_list.see(str(pid))

    def _on_period(self, key: str) -> None:
        self.chart_days = int(key)
        self._draw_chart()

    def _target_price(self) -> int:
        return int((self._detail_product or {}).get("target_price") or 0)

    def _open_best(self) -> None:
        info = getattr(self, "_detail_info", None)
        if info and info["best"] and info["best"].url:
            webbrowser.open(info["best"].url)
        else:
            self.app.ui_open_target()

    def _toggle_offers(self) -> None:
        self._offers_open = not self._offers_open
        self._fill_offers()

    def refresh_details(self, info: Optional[dict] = None) -> None:
        app, m = self.app, self.m
        raw = self._product(self.detail_pid)
        if raw is None:
            self._detail_info = self._detail_product = None
            self.d_empty.place(relx=0, rely=0, relwidth=1, relheight=1)
            for child in self.d_empty.winfo_children()[:1]:
                child.pack_configure(pady=(max(px(80), self.details_scroll.winfo_height() // 3) / UI_SCALE, 0))
            return
        self.d_empty.place_forget()
        p = self._detail_product = m.normalize_product(raw)
        st = app.current_settings()
        info = self._detail_info = info or self.product_info(p, m.load_state())
        best, current, change, low, target = info["best"], info["current"], info["change"], info["historical_low"], self._target_price()

        interval = p.get("interval_minutes")
        minutes = float(interval) if interval not in (None, "", 0) else float(st.get("interval_minutes", 15) or 15)
        parts = [p["folder"]] if p.get("folder") else []
        parts.append(self.t(f"checked every {minutes:g} min", f"перевірка кожні {minutes:g} хв"))
        if info["last_check"]:
            when = self.when(info["last_check"].strftime("%Y-%m-%d %H:%M:%S %z"))
            parts.append(self.t(f"last {when[0].lower()}{when[1:]}", f"остання {when[0].lower()}{when[1:]}"))
        sub = " · ".join(parts)
        self.d_title.configure(text=p["name"])
        self.d_sub.configure(text=sub[0].upper() + sub[1:])
        shop = best.shop if best else ""
        shop = shop if len(shop) <= 20 else shop[:19].rstrip() + "…"
        self.d_open.configure(text=f"{icon('open')}  " + (self.t(f"Open at {shop}", f"Відкрити в {shop}") if shop else self.t("Open product page", "Відкрити сторінку")))
        self._fit_header()
        if p.get("enabled", True):
            self.d_paused.grid_forget()
        else:
            self.d_paused.grid(row=1, column=0, sticky="ew", pady=(16, 0))

        self.d_vars["best"].set(self.price(current))
        if change and change[0]:
            self.d_vars["change"].set(self.change_text(change).replace("  ", " ") + " ")
            self.d_vars["change_sub"].set(self.t("in 24 hours", "за 24 години"))
        else:
            self.d_vars["change"].set("")
            self.d_vars["change_sub"].set((self.status_text(info) or self.t("Not enough history for a 24-hour change", "Ще замало історії для зміни за добу")) if change is None else
                                          self.t("No change in 24 hours", "Без змін за 24 години"))
        self.d_change_label.configure(fg=BAD if change and change[0] < 0 else GOOD)
        self.d_vars["low"].set(self.price(low))
        self.d_vars["low_sub"].set("" if not low or not current else self.t("Right now", "Просто зараз") if current <= low else
                                   self.t(f"{m.fmt_price(current - low)} less than now", f"на {m.fmt_price(current - low)} менше, ніж зараз"))
        self.d_vars["target"].set(self.price(target) if target else self.t("Not set", "Не задано"))
        self.d_vars["target_sub"].set(self.t("Set a target price", "Задати ціль") if not target else "" if not current else
                                      self.t("Reached", "Досягнуто") if current <= target else self.t(f"{m.fmt_price(current - target)} to go", f"ще {m.fmt_price(current - target)}"))
        self.d_target_sub.configure(fg=MUTED if target else ACCENT, cursor="" if target else "hand2")
        self._place_period()

        self._offers_open = False
        self._fill_offers()
        self.d_rules.set_rows([{"cells": [(name, TEXT, False), (value, colour, False)], "command": command} for name, value, colour, command in self._alert_rows(p, st)])
        self.d_sources.set_rows([self._source_row(src) for src in info["sources"]] or
                                [{"cells": [(self.t("No links yet", "Посилань ще немає"), MUTED, False), (self.t("Add a link", "Додати"), ACCENT, True)], "command": app.ui_manage_sources}])
        self._draw_chart()

    def _fill_offers(self) -> None:
        m, offers = self.m, (self._detail_info or {}).get("combined") or []
        shown = offers if self._offers_open else offers[:6]
        rows = []
        for i, o in enumerate(shown):
            diff = o.price - offers[0].price
            rows.append({"cells": [(o.shop, TEXT, i == 0), (m.source_label(o.source), MUTED, False), (m.fmt_price(o.price), TEXT, i == 0),
                                   (f"+{diff:,}".replace(",", " ") if diff else self.t("lowest", "найнижча"), MUTED, False)],
                         "command": (lambda u=o.url: webbrowser.open(u)) if o.url else None})
        if not rows:
            rows = [{"cells": [(self.t("No offers yet", "Пропозицій ще немає"), MUTED, False), ("", MUTED, False), ("", MUTED, False), ("", MUTED, False)]}]
        self.d_offers.set_rows(rows)
        if len(offers) > 6:
            self.d_all_offers.configure(text=self.t("Show fewer", "Показати менше") if self._offers_open else self.t(f"Show all {len(offers)} offers", f"Показати всі ({len(offers)})"))
            self.d_all_offers.pack(anchor="w", pady=(6, 0))
        else:
            self.d_all_offers.pack_forget()

    def _alert_rows(self, p: dict, st: dict) -> list[tuple]:
        """(name, value, colour, click action) for each rule that applies to this product."""
        app, m = self.app, self.m
        on, off = (self.t("On", "Увімк."), TEXT, None), (self.t("Off", "Вимк."), MUTED, None)

        def number(value: Any) -> str:
            return f"{float(value or 0):g}".replace(".", "," if self.is_uk() else ".")

        def either(money: Any, percent: Any) -> str:
            parts = [m.fmt_price(int(float(money)))] if float(money or 0) > 0 else []
            return self.t(" or ", " або ").join(parts + ([number(percent) + "%"] if float(percent or 0) > 0 else []))

        if not p.get("notify", True):
            return [(self.t("Alerts are off", "Сповіщення вимкнено"), self.t("Turn on", "Увімкнути"), ACCENT, app.ui_toggle_target_notify)]
        rows = [(self.t("Price reaches target", "Ціна досягає цілі"), *((m.fmt_price(self._target_price()), TEXT, None) if self._target_price() else (self.t("Set…", "Задати…"), ACCENT, app.ui_edit_product)))]
        if st.get("notify_on_price_change", True):
            rows.append((self.t("Any change of at least", "Будь-яка зміна від"), either(st.get("notify_min_change_abs", 100), st.get("notify_min_change_percent", 0.3)) or self.t("Any", "Будь-яка"), TEXT, None))
        else:
            rows.append((self.t("Any price change", "Будь-яка зміна ціни"), *off))
        drop = either(p.get("notify_drop_abs"), p.get("notify_drop_percent"))
        if drop:
            rows.append((self.t("Lowest price drops by", "Найнижча ціна падає на"), drop, TEXT, None))
        rows.append((self.t("New lowest price", "Новий мінімум"), *(on if p.get("notify_new_low", True) else off)))
        rows.append((self.t("Shops swap places", "Магазини міняються місцями"), *(on if st.get("notify_on_top_change", False) else off)))
        if float(p.get("anomaly_percent") or 0) > 0 and p.get("verify_suspicious", True):
            rows.append((self.t("Re-check jumps over", "Перевіряти стрибки понад"), number(p["anomaly_percent"]) + "%", TEXT, None))
        ways = (["Telegram"] if st.get("telegram_enabled") else []) + (["Windows"] if st.get("local_notifications_enabled") else [])
        rows.append((self.t("Sent to", "Куди надсилати"), *((" + ".join(ways), TEXT, None) if ways else (self.t("Nowhere, set up", "Нікуди, налаштувати"), WARN_DOT, lambda: self.show_page("settings")))))
        if st.get("quiet_hours_enabled"):
            rows.append((self.t("Quiet hours", "Тихі години"), f"{st.get('quiet_hours_start', '23:00')}–{st.get('quiet_hours_end', '08:00')}", TEXT, None))
        return rows

    def _source_row(self, src: dict) -> dict:
        m, t, note = self.m, src["target"], None
        if not t.get("enabled", True):
            value, colour = self.t("Turned off", "Вимкнено"), MUTED
        elif src["error"]:
            value, colour = self.t("Problem", "Проблема"), WARN_DOT
            note = (m.compact_error_string(src["error"], 140), WARN_DOT)
        elif src["ok_at"]:
            n = len(src["offers"])
            value, colour = self.t(f"{n} offer{'' if n == 1 else 's'}, {src['ok_at'].astimezone():%H:%M}", f"пропозицій: {n}, {src['ok_at'].astimezone():%H:%M}"), MUTED
            if src["ok_at"].astimezone().date() != datetime.now().date():
                value = self.when(src["ok_at"].strftime("%Y-%m-%d %H:%M:%S %z"))
        else:
            value, colour = self.t("Not checked yet", "Ще не перевірялось"), MUTED
        url = str(t.get("url", ""))
        return {"cells": [(m.source_label(str(t.get("source", ""))), TEXT, False), (value, colour, False)], "command": (lambda: webbrowser.open(url)) if url else None, "note": note}

    def _draw_chart(self) -> None:
        canvas = getattr(self, "d_chart", None)
        info = getattr(self, "_detail_info", None)
        if canvas is None or info is None:
            return
        canvas.delete("all")
        self._chart_geo = None
        w, h = canvas.winfo_width(), canvas.winfo_height()
        if w < px(200) or h < px(120):
            return  # not laid out yet; <Configure> follows
        by = self._history()
        cutoff = time.time() - self.chart_days * 86400 if self.chart_days else 0
        note = ""
        series: dict[str, list[tuple[float, int]]] = {}
        for attempt in (cutoff, 0):
            for t in info["targets"]:
                src = str(t.get("source", ""))
                for ts, price, _source, _shop in by.get(str(t.get("id")), []):
                    if ts >= attempt:
                        series.setdefault(src, []).append((ts, price))
            if series or not attempt:
                break
            note = self.t(f"Nothing in the last {self.chart_days} days — showing all history.", f"За останні {self.chart_days} днів даних немає — показано всю історію.")
        # One point per day per source: the lowest price seen that day.
        daily: dict[str, list[tuple[float, int]]] = {}
        for src, pts in series.items():
            per_day: dict[str, tuple[float, int]] = {}
            for ts, price in pts:
                day = datetime.fromtimestamp(ts).strftime("%Y-%m-%d")
                prev = per_day.get(day)
                if prev is None or price < prev[1]:
                    per_day[day] = (ts, price)
            daily[src] = sorted(per_day.values())
        points = [p for pts in daily.values() for p in pts]
        if not points:
            canvas.create_text(w / 2, h / 2, text=self.t("No price history for this period yet.", "За цей період історії цін ще немає."), fill=MUTED, font=(FONT, 10))
            self._show_note(note)
            return
        lo = min(p[1] for p in points)
        hi = max(p[1] for p in points)
        # A nearly flat price gets a range of at least 2%, or every small step would look like a cliff.
        spare = max(hi * 0.02 - (hi - lo), 4 - (hi - lo), 0) / 2
        lo, hi = lo - spare, hi + spare
        # The target line is drawn when it does not squeeze the prices into a corner.
        target = self._target_price()
        if target and max(hi, target) - min(lo, target) <= 2.5 * (hi - lo):
            lo, hi = min(lo, target), max(hi, target)
        else:
            target = 0
        ticks = nice_ticks(lo, hi, 5 if h >= px(260) else 4)
        plo, phi = ticks[0], ticks[-1]
        t0 = min(p[0] for p in points)
        t1 = max(p[0] for p in points)
        def money(value: float) -> str:
            return f"{int(value):,}".replace(",", " ")

        label_w = max(font_of(canvas, 9).measure(money(v)) for v in (plo, phi))
        x0, x1, y0, y1 = label_w + px(18), w - px(14), px(24), h - px(30)

        def xy(ts: float, price: float) -> tuple[float, float]:
            x = x0 + (ts - t0) / max(t1 - t0, 1) * (x1 - x0) if t1 > t0 else (x0 + x1) / 2
            y = y1 - (price - plo) / max(phi - plo, 1) * (y1 - y0)
            return x, y

        tick_ys = [y1 - (v - plo) / max(phi - plo, 1) * (y1 - y0) for v in ticks]
        ordered = sorted(daily.items(), key=lambda kv: 0 if kv[0] == "hotline" else 1, reverse=True)  # Hotline on top
        ty = xy(t0, target)[1] if target else None
        px_series = [(src, [xy(ts, p) for ts, p in pts]) for src, pts in ordered]
        photo = render_chart_image(w, h, (x0, y0, x1, y1), tick_ys,
                                   [(SOURCE_COLORS.get(src, OTHER_SOURCE), pts) for src, pts in px_series],
                                   target_y=ty) if Image is not None else None
        if photo is not None:
            self._chart_photo = photo  # keep a reference so Tk does not drop the image
            canvas.create_image(0, 0, image=photo, anchor="nw")
        else:
            for y in tick_ys:
                canvas.create_line(x0, y, x1, y, fill=DIVIDER)
            if ty is not None:
                canvas.create_line(x0, ty, x1, ty, fill=ACCENT, dash=(6, 4))
            for src, pts in px_series:
                if len(pts) >= 2:
                    canvas.create_line(*[c for p in monotone_curve(pts) for c in p], fill=SOURCE_COLORS.get(src, OTHER_SOURCE), width=2.5, capstyle="round", joinstyle="round")
        for v, y in zip(ticks, tick_ys, strict=True):
            canvas.create_text(0, y, text=money(v), anchor="w", fill=MUTED, font=(FONT, 9))

        days = sorted({datetime.fromtimestamp(p[0]).date() for p in points})
        months = UK_MONTHS if self.is_uk() else EN_MONTHS
        last_x = -1e9
        for d in days:
            ts = datetime(d.year, d.month, d.day, 12).timestamp()
            x, _ = xy(min(max(ts, t0), t1), lo)
            if x - last_x < max(px(64), (x1 - x0) / 7):
                continue
            last_x = x
            canvas.create_text(x, y1 + px(10), text=f"{d.day} {months[d.month - 1]}", fill=MUTED, font=(FONT, 9), anchor="nw" if x - x0 < px(20) else "n" if x1 - x > px(20) else "ne")
        curves = {src: monotone_curve(pts) for src, pts in px_series if pts}
        if ty is not None:
            self._label_beside(canvas, self.t(f"Target {money(target)}", f"Ціль {money(target)}"), ACCENT, ty, x0, x1, y1, curves)
        self._label_lines(canvas, curves, (x0, y0, x1, y1), ty)
        # Hover data: one entry per day with each source's price.
        by_day: dict[str, dict] = {}
        for src, pts in daily.items():
            for ts, price in pts:
                key = datetime.fromtimestamp(ts).strftime("%Y-%m-%d")
                entry = by_day.setdefault(key, {"xs": [], "prices": {}})
                entry["xs"].append(xy(ts, price)[0])
                entry["prices"][src] = (price, xy(ts, price)[1])
        self._chart_geo = {"x0": x0, "x1": x1, "y0": y0, "y1": y1, "w": w,
                           "days": sorted((sum(e["xs"]) / len(e["xs"]), key, e["prices"]) for key, e in by_day.items())}
        self._show_note(note)

    def _show_note(self, note: str) -> None:
        self.d_note.set(note)
        if note:
            self.d_note_label.grid(row=3, column=0, sticky="w", pady=(10, 0))
        else:
            self.d_note_label.grid_forget()

    @staticmethod
    def _span(curve: list[tuple[float, float]], xa: float, xb: float) -> Optional[tuple[float, float]]:
        """Highest and lowest point (screen y) of a line between two x positions; None if it is not there."""
        if not curve or curve[-1][0] < xa or curve[0][0] > xb:
            return None
        ys = [y for x, y in curve if xa <= x <= xb]
        for edge in (xa, xb):
            for (ax, ay), (bx, by) in zip(curve, curve[1:], strict=False):
                if ax <= edge <= bx and bx > ax:
                    ys.append(ay + (by - ay) * (edge - ax) / (bx - ax))
                    break
        return (min(ys), max(ys)) if ys else None

    def _label_beside(self, canvas: tk.Canvas, text: str, colour: str, y: float, x0: float, x1: float, y1: float, curves: dict) -> None:
        """Name of a horizontal line: above it at the left or the right end, wherever no price line runs."""
        width, height = font_of(canvas, 9, "bold").measure(text), px(18)
        places = [(xa, top) for top in (y - height, y + px(2)) for xa in (x0 + px(8), x1 - width - px(8)) if top + height <= y1 + px(4) or top < y]
        for xa, top in places:
            spans = [self._span(c, xa - px(4), xa + width + px(4)) for c in curves.values()]
            if all(s is None or s[1] < top - px(2) or s[0] > top + height + px(2) for s in spans):
                break
        else:
            xa, top = places[0]
        canvas.create_text(xa, top + height / 2, text=text, anchor="w", fill=colour, font=(FONT, 9, "bold"), tags="target")

    def _label_lines(self, canvas: tk.Canvas, curves: dict, plot: tuple[float, float, float, float], target_y: Optional[float]) -> None:
        """Write each site's name next to its line. Where the lines leave no room: a legend on top."""
        x0, y0, x1, y1 = plot
        names = {src: self.m.source_label(src) for src in curves}
        font, height, gap = font_of(canvas, 9, "bold"), px(16), px(5)
        for share in (0.36, 0.26, 0.46, 0.56, 0.16, 0.66, 0.76):
            cx, placed = x0 + (x1 - x0) * share, {}
            for src, curve in curves.items():
                half = font.measure(names[src]) / 2 + px(4)
                own = self._span(curve, cx - half, cx + half)
                if own is None or curve[0][0] > cx - half or curve[-1][0] < cx + half:
                    break
                others = [s for k, c in curves.items() if k != src and (s := self._span(c, cx - half, cx + half))]
                for top in (own[0] - gap - height, own[1] + gap):
                    clear = all(s[1] < top or s[0] > top + height for s in others)
                    clear = clear and all(abs(t - top) >= height for t in placed.values())
                    if clear and top >= y0 - height and top + height <= y1 and (target_y is None or not top - px(2) < target_y < top + height + px(2)):
                        placed[src] = top
                        break
                else:
                    break
            if len(placed) == len(curves):
                for src, top in placed.items():
                    canvas.create_text(cx, top + height / 2, text=names[src], fill=SOURCE_LABEL_COLORS.get(src, OTHER_SOURCE), font=(FONT, 9, "bold"), tags="name")
                return
        x = x1
        for src in sorted(curves, key=lambda s: s == "hotline"):
            x -= font.measure(names[src])
            canvas.create_text(x, px(8), text=names[src], anchor="w", fill=SOURCE_LABEL_COLORS.get(src, OTHER_SOURCE), font=(FONT, 9, "bold"), tags="name")
            canvas.create_line(x - px(20), px(8), x - px(6), px(8), fill=SOURCE_COLORS.get(src, OTHER_SOURCE), width=px(3))
            x -= px(36)

    def _chart_hover(self, event=None) -> None:
        canvas, geo = self.d_chart, getattr(self, "_chart_geo", None)
        canvas.delete("hover")
        if event is None or not geo or not geo["days"] or not (geo["x0"] - px(12) <= event.x <= geo["x1"] + px(12)):
            return
        xs = [d[0] for d in geo["days"]]
        i = min(range(len(xs)), key=lambda k: abs(xs[k] - event.x))
        x, key, prices = geo["days"][i]
        canvas.create_line(x, geo["y0"], x, geo["y1"], fill="#B7C4C0", dash=(3, 3), tags="hover")
        lines = []
        for src in sorted(prices, key=lambda s: 0 if s == "hotline" else 1):
            price, y = prices[src]
            colour = SOURCE_COLORS.get(src, OTHER_SOURCE)
            r = px(5)
            canvas.create_oval(x - r, y - r, x + r, y + r, fill=colour, outline=SURFACE, width=px(2), tags="hover")
            lines.append((colour, f"{self.m.source_label(src)}: {self.m.fmt_price(price)}"))
        d = datetime.strptime(key, "%Y-%m-%d")
        months = UK_MONTHS if self.is_uk() else EN_MONTHS
        title = f"{d.day} {months[d.month - 1]} {d.year}"
        f_bold, f_reg = (FONT, 9, "bold"), (FONT, 9)
        try:
            width = max([tkfont.Font(family=FONT, size=9, weight="bold").measure(title)] + [tkfont.Font(family=FONT, size=9).measure(t) + px(14) for _c, t in lines]) + px(20)
        except Exception:
            width = px(170)
        height = px(22) + px(18) * len(lines)
        bx = x + px(14) if x + px(14) + width < geo["w"] - px(4) else x - px(14) - width
        by_ = geo["y0"] + px(6)
        canvas.create_rectangle(bx, by_, bx + width, by_ + height, fill=SURFACE, outline=BORDER, tags="hover")
        canvas.create_text(bx + px(10), by_ + px(12), text=title, anchor="w", fill=TEXT, font=f_bold, tags="hover")
        for n, (colour, text) in enumerate(lines):
            ty = by_ + px(30) + px(18) * n
            canvas.create_oval(bx + px(10), ty - px(3), bx + px(16), ty + px(3), fill=colour, outline=colour, tags="hover")
            canvas.create_text(bx + px(22), ty, text=text, anchor="w", fill=TEXT_2, font=f_reg, tags="hover")

    # ================================================================ ACTIVITY
    def _build_activity(self, parent: tk.Misc) -> tk.Frame:
        app = self.app
        page = self._page(parent)
        actions = self._header(page, self.t("Alerts & activity", "Сповіщення й журнал"), self.t(
            "Every alert sent to you, and a technical log of each check.", "Усі надіслані сповіщення та технічний журнал перевірок."))
        self.activity_seg = Tabs(actions, [("alerts", self.t("Alerts sent", "Надіслані сповіщення")), ("log", self.t("Technical log", "Технічний журнал"))],
                                 self.show_activity, bg=BG)
        self.activity_seg.pack(side="right")
        stack = tk.Frame(page, bg=BG)
        stack.pack(fill="both", expand=True, pady=(18, 0))
        stack.rowconfigure(0, weight=1)
        stack.columnconfigure(0, weight=1)

        # Alerts list.
        alerts = tk.Frame(stack, bg=BG)
        alerts.grid(row=0, column=0, sticky="nsew")
        box = card(alerts)
        box.pack(fill="both", expand=True)
        bar = tk.Frame(box, bg=SURFACE, padx=14, pady=10)
        bar.pack(fill="x")
        self.activity_summary = tk.StringVar(value="")
        label(bar, textvariable=self.activity_summary, fg=MUTED, size=9).pack(side="left")
        ttk.Button(bar, text=self.t("Full history…", "Уся історія…"), style="Link.TButton", command=app.ui_notification_history).pack(side="right")
        ttk.Button(bar, text=self.t("Refresh", "Оновити"), style="Link.TButton", command=lambda: self.refresh_activity(force=True)).pack(side="right", padx=(0, 6))
        tk.Frame(box, bg=DIVIDER, height=1).pack(fill="x")
        tf = tk.Frame(box, bg=SURFACE)
        tf.pack(fill="both", expand=True)
        tf.columnconfigure(0, weight=1)
        tf.rowconfigure(0, weight=1)
        cols = ("when", "product", "what", "delivery")
        tree = ttk.Treeview(tf, columns=cols, show="headings", style="Activity.Treeview", selectmode="browse")
        for c, txt, w, stretch in (("when", self.t("When", "Коли"), 120, False), ("product", self.t("Product", "Товар"), 180, False),
                                   ("what", self.t("What happened", "Що сталося"), 420, True), ("delivery", self.t("Delivery", "Доставка"), 170, False)):
            tree.heading(c, text=txt, anchor="w")
            tree.column(c, width=w, minwidth=80, stretch=stretch, anchor="w")
        tree.tag_configure("drop", foreground=BAD)
        tree.tag_configure("rise", foreground=GOOD)
        tree.tag_configure("error", foreground=WARN_DOT)
        tree.tag_configure("quiet", foreground=DISABLED)
        ysb = ttk.Scrollbar(tf, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=ysb.set)
        tree.grid(row=0, column=0, sticky="nsew")
        ysb.grid(row=0, column=1, sticky="ns")
        self.activity_tree = tree
        tk.Frame(box, bg=DIVIDER, height=1).pack(fill="x")
        foot = tk.Frame(box, bg=SURFACE, padx=14, pady=10)
        foot.pack(fill="x")
        ttk.Button(foot, text=self.t("Copy message", "Копіювати"), command=self._copy_alert).pack(side="left")
        ttk.Button(foot, text=self.t("Send again", "Надіслати знову"), command=self._resend_alert).pack(side="left", padx=(6, 0))
        self.activity_alerts = alerts

        # Technical log.
        logf = tk.Frame(stack, bg=BG)
        logf.grid(row=0, column=0, sticky="nsew")
        lbox = card(logf)
        lbox.pack(fill="both", expand=True)
        lbar = tk.Frame(lbox, bg=SURFACE, padx=14, pady=10)
        lbar.pack(fill="x")
        ttk.Button(lbar, text=self.t("Refresh", "Оновити"), command=lambda: app.refresh_log_view(False)).pack(side="left")
        ttk.Button(lbar, text=self.t("Copy", "Копіювати"), command=app.copy_log_text).pack(side="left", padx=(6, 0))
        ttk.Button(lbar, text=self.t("Open log file", "Відкрити файл журналу"), command=app.open_log_file).pack(side="left", padx=(6, 0))
        ttk.Button(lbar, text=self.t("Clear log", "Очистити журнал"), style="Danger.TButton", command=app.clear_log).pack(side="right")
        lf = tk.Frame(lbox, bg=LOG_BG)
        lf.pack(fill="both", expand=True, padx=1, pady=(0, 1))
        lf.columnconfigure(0, weight=1)
        lf.rowconfigure(0, weight=1)
        app.log_text = tk.Text(lf, wrap="word", font=("Consolas", 9), state="disabled", bg=LOG_BG, fg=LOG_FG, bd=0,
                               padx=12, pady=10, insertbackground=LOG_FG, selectbackground="#1E4C44", selectforeground="#FFFFFF", relief="flat")
        lsb = ttk.Scrollbar(lf, orient="vertical", command=app.log_text.yview)
        app.log_text.configure(yscrollcommand=lsb.set)
        app.log_text.grid(row=0, column=0, sticky="nsew")
        lsb.grid(row=0, column=1, sticky="ns")
        app.log_text.bind("<Control-c>", app.copy_log_text)
        app.log_text.bind("<Control-C>", app.copy_log_text)
        app.log_text.bind("<Button-3>", app.show_log_context_menu)
        self.activity_log = logf

        help_box = card(page)
        help_box.pack(fill="x", pady=(14, 0))
        hin = tk.Frame(help_box, bg=SURFACE, padx=18, pady=12)
        hin.pack(fill="x")
        txt = tk.Frame(hin, bg=SURFACE)
        txt.pack(side="left", fill="x", expand=True)
        label(txt, self.t("Something not working?", "Щось не працює?"), size=10, weight="bold").pack(anchor="w")
        label(txt, self.t("Copy a diagnostics report and send it to support. It never includes your Telegram token.",
                          "Скопіюй діагностичний звіт і надішли його в підтримку. Токен Telegram у звіт не потрапляє."), fg=MUTED, size=9, wrap=520).pack(anchor="w")
        ttk.Button(hin, text=self.t("Copy diagnostics", "Копіювати діагностику"), command=app.copy_diagnostics).pack(side="right")
        self.show_activity_mode("alerts")
        return page

    def show_activity(self, mode: str) -> None:
        if self.page != "activity":
            self.show_page("activity")
        self.show_activity_mode(mode)

    def show_activity_mode(self, mode: str) -> None:
        self._activity_mode = mode
        self.activity_seg.select(mode)
        (self.activity_log if mode == "log" else self.activity_alerts).tkraise()
        if mode == "log":
            self.app._last_log_snapshot = "__force__"
            self.app.refresh_log_view(False)

    def _describe(self, row: dict) -> tuple[str, str, str]:
        """Return (what happened, delivery, tag) in plain language."""
        event = str(row.get("event") or "")
        status = str(row.get("status") or "")
        lines = [ln.strip() for ln in strip_html(row.get("message") or "").splitlines() if ln.strip()]
        detail = next((ln for ln in lines[1:] if "→" in ln and ("⬇" in ln or "⬆" in ln)), "")
        tag = ""
        if event == "unchanged" or (not lines and status.startswith("skipped")):
            what = self.t("Checked all products — no price changes", "Перевірено всі товари — цін не змінилося")
            tag = "quiet"
        elif event == "change" and detail:
            arrow_down = "⬇" in detail
            clean = re.sub(r"^[⬇⬆️\s]+", "", detail).replace("️", "").strip()
            more = sum(1 for ln in lines if ("⬇" in ln or "⬆" in ln) and "→" in ln) - 1
            what = (self.t("▼ Price drop: ", "▼ Ціна впала: ") if arrow_down else self.t("▲ Price rise: ", "▲ Ціна зросла: ")) + clean
            if more > 0:
                what += self.t(f"  (+{more} more)", f"  (+ще {more})")
            tag = "drop" if arrow_down else "rise"
        elif event in ("error",) or "error" in event:
            what = self.t("Error: ", "Помилка: ") + (lines[1] if len(lines) > 1 else (lines[0] if lines else ""))
            tag = "error"
        elif event in ("initial", "initial_snapshot"):
            what = self.t("First snapshot of prices saved", "Збережено перший знімок цін")
        elif event in ("threshold",):
            what = self.t("Price alert: ", "Цінова подія: ") + (lines[1] if len(lines) > 1 else "")
        elif event == "manual_resend":
            what = self.t("Message sent again manually", "Повідомлення надіслано повторно вручну")
        else:
            what = lines[0] if lines else (event or "—")
        if status.startswith("sent"):
            channel = str(row.get("channel") or "Telegram")
            delivery = self.t(f"Delivered via {channel}", f"Надіслано в {channel}")
            if "parts" in status:
                delivery += self.t(" (grouped)", " (групою)")
        elif status.startswith("skipped: credentials"):
            delivery = self.t("Not sent — no bot token or chat ID", "Не надіслано — немає токена бота або chat ID")
            tag = tag or "error"
        elif status.startswith("queued (no connection)"):
            delivery = self.t("Will be sent when Telegram is reachable", "Буде надіслано, коли Telegram стане доступним")
        elif status.startswith("skipped"):
            delivery = self.t("Not sent — nothing changed", "Не надсилалось — без змін")
        elif "quiet" in status or "queued" in status:
            delivery = self.t("Held for quiet hours", "Затримано на тихі години")
        elif status:
            delivery = self.t("Failed: ", "Помилка: ") + status
            tag = tag or "error"
        else:
            delivery = "—"
        return what, delivery, tag

    def refresh_activity(self, force: bool = False) -> None:
        if not force and time.time() - self._last_activity_refresh < 1.0:
            return
        self._last_activity_refresh = time.time()
        tree = self.activity_tree
        sel = tree.selection()
        for iid in tree.get_children():
            tree.delete(iid)
        self._activity_rows.clear()
        rows = self._notifications(600)[-400:]
        today = datetime.now().astimezone().date()
        sent_today = 0
        for i, row in enumerate(reversed(rows)):
            iid = f"a{i}"
            self._activity_rows[iid] = row
            what, delivery, tag = self._describe(row)
            dt = parse_ts(row.get("timestamp"))
            if dt and dt.date() == today and str(row.get("status", "")).startswith("sent"):
                sent_today += 1
            tree.insert("", "end", iid=iid, tags=(tag,) if tag else (), values=(
                self.when(row.get("timestamp")), row.get("product") or "—", what, delivery))
        for iid in sel:
            if tree.exists(iid):
                tree.selection_set(iid)
        self.activity_summary.set(self.t(f"{len(rows)} recent events · {sent_today} alerts sent today", f"Останніх подій: {len(rows)} · сьогодні надіслано: {sent_today}") if rows else
                                  self.t("No alerts yet. They appear here after the first check.", "Сповіщень ще немає. Вони з’являться після першої перевірки."))

    def _selected_alert(self) -> Optional[dict]:
        sel = self.activity_tree.selection()
        if not sel:
            self.app.show_message(self.t("Select an alert in the list first.", "Спочатку вибери сповіщення у списку."), parent=self.app.root)
            return None
        return self._activity_rows.get(sel[0])

    def _copy_alert(self) -> None:
        row = self._selected_alert()
        if not row:
            return
        msg = strip_html(row.get("message") or "")
        self.app.root.clipboard_clear()
        self.app.root.clipboard_append(msg)

    def _resend_alert(self) -> None:
        row = self._selected_alert()
        if not row:
            return
        msg = str(row.get("message") or "")
        if not msg:
            self.app.show_message(self.t("This entry has no message to send.", "Цей запис не містить повідомлення."), parent=self.app.root)
            return
        if not self.app.ask_yes_no(self.t("Send this message to Telegram again?", "Надіслати це повідомлення в Telegram ще раз?"), parent=self.app.root):
            return
        self.app.resend_notification(row, self.app.root, lambda: self.refresh_activity(force=True))

    # ================================================================ SETTINGS
    def _init_settings_vars(self) -> None:
        """Values behind the Settings page. They exist from the start: saving and restoring use them
        even if the page itself was never opened."""
        app, m = self.app, self.m
        st = app.current_settings()
        v = app.vars
        v["interval_minutes"] = tk.StringVar(value=str(st.get("interval_minutes", 15)))
        v["top_n"] = tk.StringVar(value=str(st.get("top_n", 5)))
        v["autostart"] = tk.BooleanVar(value=bool(st.get("autostart", True)))
        v["start_in_tray"] = tk.BooleanVar(value=bool(st.get("start_in_tray", True)))
        v["run_update_on_startup"] = tk.BooleanVar(value=bool(st.get("run_update_on_startup", True)))
        v["local_notifications_enabled"] = tk.BooleanVar(value=bool(st.get("local_notifications_enabled", True)))
        v["notify_on_price_change"] = tk.BooleanVar(value=bool(st.get("notify_on_price_change", True)))
        v["notify_on_top_change"] = tk.BooleanVar(value=bool(st.get("notify_on_top_change", True)))
        v["language"] = tk.StringVar(value="Українська" if m.language_code(st) == "uk" else "English")
        v["notify_min_change_abs"] = tk.StringVar(value=str(st.get("notify_min_change_abs", 100)))
        v["notify_min_change_percent"] = tk.StringVar(value=str(st.get("notify_min_change_percent", 0.3)))
        v["telegram_enabled"] = tk.BooleanVar(value=bool(st.get("telegram_enabled", False)))
        v["telegram_bot_token"] = tk.StringVar(value=st.get("telegram_bot_token", ""))
        v["telegram_chat_id"] = tk.StringVar(value=st.get("telegram_chat_id", ""))
        v["telegram_notify_errors"] = tk.BooleanVar(value=bool(st.get("telegram_notify_errors", True)))
        v["telegram_notify_every_check"] = tk.BooleanVar(value=bool(st.get("telegram_notify_every_check", False)))
        v["telegram_skip_unchanged"] = tk.BooleanVar(value=bool(st.get("telegram_skip_unchanged", True)))
        v["telegram_notify_initial"] = tk.BooleanVar(value=bool(st.get("telegram_notify_initial", True)))
        v["telegram_digest_mode"] = tk.BooleanVar(value=bool(st.get("telegram_digest_mode", False)))
        v["telegram_compact_mode"] = tk.BooleanVar(value=bool(st.get("telegram_compact_mode", True)))
        v["quiet_hours_enabled"] = tk.BooleanVar(value=bool(st.get("quiet_hours_enabled", False)))
        v["quiet_hours_start"] = tk.StringVar(value=str(st.get("quiet_hours_start", "23:00")))
        v["quiet_hours_end"] = tk.StringVar(value=str(st.get("quiet_hours_end", "08:00")))
        v["quiet_hours_critical_bypass"] = tk.BooleanVar(value=bool(st.get("quiet_hours_critical_bypass", True)))
        freq = str(st.get("update_check_frequency", "daily"))
        v["update_check_frequency"] = tk.StringVar(value=freq if freq in ("daily", "weekly", "off") else "daily")
        v["update_auto_install"] = tk.BooleanVar(value=bool(st.get("update_auto_install", False)))
        app.telegram_templates_data = m.normalize_telegram_templates(st.get("telegram_templates"))
        app.telegram_test_bot_token_data = str(st.get("telegram_template_test_bot_token", ""))
        app.telegram_test_chat_id_data = str(st.get("telegram_template_test_chat_id", ""))
        app.seller_aliases_data = m.parse_seller_aliases(st.get("seller_aliases", {}))
        app.update_manifest_url_data = str(st.get("update_manifest_url", "") or "")
        app.telegram_status_var = tk.StringVar(value="")

    def _build_settings(self, parent: tk.Misc) -> tk.Frame:
        app, m = self.app, self.m
        v = app.vars
        outer = tk.Frame(parent, bg=BG)
        outer.rowconfigure(1, weight=1)
        outer.columnconfigure(0, weight=1)
        top = tk.Frame(outer, bg=BG, padx=28, pady=22)
        top.grid(row=0, column=0, sticky="ew")
        actions = self._header(top, self.t("Settings", "Налаштування"), self.t(
            "These apply to all products. Each product can override them in Edit product.",
            "Діють для всіх товарів. Для окремого товару їх можна змінити в «Редагувати»."))
        ttk.Button(actions, text=self.t("Save changes", "Зберегти зміни"), style="Accent.TButton", command=app.ui_save).pack(side="right")
        ttk.Button(actions, text=self.t("Save & check now", "Зберегти й перевірити"), command=lambda: app.ui_save(check_now=True)).pack(side="right", padx=(0, 8))
        self.save_state_label = label(actions, bg=BG, fg=GOOD, size=9, weight="bold", compound="right")
        self.save_state_label.pack(side="right", padx=(0, 12))

        def show_save_state(*_):
            # "Saved ✓": the check is drawn as an image, the text keeps Segoe UI glyphs only.
            raw = str(app.save_status_var.get())
            done = raw.rstrip().endswith("✓")
            img = check_image(GOOD, BG, 12) if done else None
            self.save_state_label.configure(text=raw.replace("✓", "").rstrip() + (" " if img else ""), image=img or "")
            self.save_state_label.image = img
        app.save_status_var.trace_add("write", show_save_state)
        show_save_state()

        sf = ScrollFrame(outer)
        sf.grid(row=1, column=0, sticky="nsew")
        grid = tk.Frame(sf.inner, bg=BG, padx=28)
        grid.pack(fill="both", expand=True, pady=(0, 24))
        grid.columnconfigure(0, weight=1, uniform="settings")
        grid.columnconfigure(1, weight=1, uniform="settings")
        colL = tk.Frame(grid, bg=BG)
        colL.grid(row=0, column=0, sticky="nsew", padx=(0, 7))
        colR = tk.Frame(grid, bg=BG)
        colR.grid(row=0, column=1, sticky="nsew", padx=(7, 0))

        # Schedule.
        body = self._settings_card(colL, self.t("Checking schedule", "Розклад перевірок"))
        self._sentence(body, [self.t("Check prices every", "Перевіряти ціни кожні"), ("entry", v["interval_minutes"], 6), self.t("minutes", "хв")])
        self._sentence(body, [self.t("Keep the cheapest", "Зберігати найдешевші"), ("spin", v["top_n"], 4), self.t("offers per shop site", "пропозицій з кожного сайту")])
        self._divider(body)
        self._toggle_row(body, self.t("Start with Windows", "Запускати разом з Windows"), v["autostart"], self.t("Runs quietly in the system tray.", "Працює тихо в системному треї."))
        self._toggle_row(body, self.t("Start hidden in the tray", "Запускати згорнутою в трей"), v["start_in_tray"],
                         self.t("Off — the window opens every time the app starts.", "Вимкнено — вікно відкривається при кожному запуску."))
        self._toggle_row(body, self.t("Check as soon as the app opens", "Перевіряти одразу після запуску"), v["run_update_on_startup"], self.t("Otherwise waits for the next scheduled check.", "Інакше чекає наступної перевірки за розкладом."))
        label(body, self.t("Minimum interval: 0.5 min.", "Мінімальний інтервал: 0,5 хв."), fg=MUTED, size=9).pack(anchor="w", pady=(6, 0))

        # Price change rules.
        body = self._settings_card(colL, self.t("What counts as a price change", "Що вважати зміною ціни"))
        label(body, self.t("Alert me when a price moves by at least", "Сповіщати, коли ціна зміниться щонайменше на"), size=10).pack(anchor="w", pady=(4, 0))
        self._sentence(body, [("entry", v["notify_min_change_abs"], 7), self.t("грн  or", "грн  або"), ("entry", v["notify_min_change_percent"], 5), "%"])
        self._divider(body)
        self._toggle_row(body, self.t("Price changes", "Зміни цін"), v["notify_on_price_change"])
        self._toggle_row(body, self.t("Shops swap places in the top list", "Магазини міняються місцями в TOP"), v["notify_on_top_change"], self.t("Even if no price changed.", "Навіть якщо ціни не змінилися."))
        self._toggle_row(body, self.t("Also show a Windows pop-up", "Також показувати сповіщення Windows"), v["local_notifications_enabled"])

        # Quiet hours.
        body = self._settings_card(colL, self.t("Quiet hours", "Тихі години"), toggle=v["quiet_hours_enabled"])
        self._sentence(body, [self.t("Hold alerts from", "Затримувати сповіщення з"), ("entry", v["quiet_hours_start"], 6), self.t("to", "до"), ("entry", v["quiet_hours_end"], 6)])
        self._toggle_row(body, self.t("Target price, big drops and new lows still come through", "Цільова ціна, великі знижки й нові мінімуми надходять і вночі"), v["quiet_hours_critical_bypass"])
        label(body, self.t("Held alerts arrive together when quiet hours end. Use 24-hour time, e.g. 23:00.", "Затримані сповіщення прийдуть разом після тихих годин. Формат 24 год, напр. 23:00."), fg=MUTED, size=9, wrap=400).pack(anchor="w", pady=(6, 0))

        # Updates.
        self._build_updates_card(colL)

        # Telegram.
        body = self._settings_card(colR, self.t("Telegram alerts", "Сповіщення Telegram"), toggle=v["telegram_enabled"])
        label(body, self.t("Bot token", "Токен бота"), fg=TEXT_2, size=9, weight="bold").pack(anchor="w")
        token_row = tk.Frame(body, bg=SURFACE)
        token_row.pack(fill="x", pady=(4, 10))
        token = ttk.Entry(token_row, textvariable=v["telegram_bot_token"], show="•")
        token.pack(side="left", fill="x", expand=True)
        app._bind_entry_edit_actions(token)
        label(body, "Chat ID", fg=TEXT_2, size=9, weight="bold").pack(anchor="w")
        chat_row = tk.Frame(body, bg=SURFACE)
        chat_row.pack(fill="x", pady=(4, 8))
        chat = ttk.Entry(chat_row, textvariable=v["telegram_chat_id"])
        chat.pack(side="left", fill="x", expand=True)
        app._bind_entry_edit_actions(chat)
        ttk.Button(chat_row, text=self.t("Detect", "Знайти"), command=app.ui_detect_chat_id).pack(side="left", padx=(8, 0))
        btns = tk.Frame(body, bg=SURFACE)
        btns.pack(fill="x", pady=(2, 4))
        ttk.Button(btns, text=f"{icon('send')}  " + self.t("Send a test message", "Надіслати тест"), command=app.ui_test_telegram).pack(side="left")
        ttk.Button(btns, text=self.t("Message templates…", "Шаблони повідомлень…"), command=app.ui_open_telegram_template_editor).pack(side="left", padx=(8, 0))
        label(body, textvariable=app.telegram_status_var, fg=ACCENT_HOVER, size=9, wrap=420).pack(anchor="w", pady=(2, 0))
        self._divider(body)
        self._toggle_row(body, self.t("Stay silent when nothing changed", "Не надсилати, якщо нічого не змінилося"), v["telegram_skip_unchanged"], self.t("Recommended. No hourly “all the same” messages.", "Рекомендовано. Без щогодинних «без змін»."))
        self._toggle_row(body, self.t("Short, compact messages", "Короткі компактні повідомлення"), v["telegram_compact_mode"])
        self._toggle_row(body, self.t("Combine all changes from one check into one message", "Об’єднувати всі зміни перевірки в одне повідомлення"), v["telegram_digest_mode"])
        self._toggle_row(body, self.t("Send the first price snapshot of a new product", "Надсилати перший знімок цін нового товару"), v["telegram_notify_initial"])
        self._toggle_row(body, self.t("Tell me when a site can’t be checked", "Повідомляти, якщо сайт не вдалося перевірити"), v["telegram_notify_errors"])
        self._toggle_row(body, self.t("Send the full top list after every check", "Надсилати повний TOP після кожної перевірки"), v["telegram_notify_every_check"])

        # Language & data.
        body = self._settings_card(colR, self.t("Language & data", "Мова й дані"))
        lang_row = tk.Frame(body, bg=SURFACE)
        lang_row.pack(fill="x")
        label(lang_row, self.t("Language", "Мова"), size=10).pack(side="left")
        lang_seg = Segmented(lang_row, [("English", "English"), ("Українська", "Українська")],
                             lambda k: v["language"].set(k), bg=HOVER, outer_bg=SURFACE, value=v["language"].get())
        lang_seg.pack(side="right")
        v["language"].trace_add("write", lambda *_: lang_seg.select(v["language"].get()))
        label(body, self.t("A new language applies after the app restarts.", "Нова мова застосовується після перезапуску."), fg=MUTED, size=9).pack(anchor="w", pady=(4, 0))
        self._divider(body)
        data_btns = tk.Frame(body, bg=SURFACE)
        data_btns.pack(fill="x")
        for i, (text, cmd) in enumerate((
            (self.t("Back up everything", "Резервна копія"), app.ui_backup_all_data),
            (self.t("Restore a backup", "Відновити копію"), app.ui_restore_all_data),
            (self.t("Open data folder", "Відкрити дані"), app.on_open_folder),
            (self.t("Open backups folder", "Відкрити копії"), app.on_open_backups_folder),
        )):
            ttk.Button(data_btns, text=text, command=cmd).grid(row=i // 2, column=i % 2, sticky="ew", padx=(0 if i % 2 == 0 else 6, 0), pady=(0, 6))
        data_btns.columnconfigure(0, weight=1)
        data_btns.columnconfigure(1, weight=1)
        label(body, self.t("Backups include products, history, templates, Telegram settings and logs.", "Копія містить товари, історію, шаблони, налаштування Telegram і журнали."), fg=MUTED, size=9, wrap=420).pack(anchor="w")

        # Advanced.
        body = self._settings_card(colR, self.t("Advanced", "Додатково"), sub=self.t("Most people never need these.", "Зазвичай це не потрібно змінювати."))
        for title, sub, cmd in (
            (self.t("How pages are checked", "Як перевіряються сторінки"), self.t("Browser, visibility, timeouts and retries", "Браузер, видимість, таймаути й повтори"), app.ui_checking_settings),
            (self.t("Same shop, different names", "Один магазин — різні назви"), self.t("Merge sellers such as “MiyDim” and “Мій Дім”", "Об’єднати продавців на кшталт «MiyDim» і «Мій Дім»"), app.ui_edit_seller_aliases),
            (self.t("Notification history", "Історія сповіщень"), self.t("Every message with resend and copy", "Усі повідомлення з повторним надсиланням"), app.ui_notification_history),
        ):
            self._link_row(body, title, sub, cmd)
        label(body, f"{self.t('Portable data', 'Портативні дані')}: {m.APP_DIR}", fg=MUTED, size=8, wrap=420).pack(anchor="w", pady=(8, 0))

        for var in app.vars.values():
            try:
                var.trace_add("write", app.mark_settings_dirty)
            except Exception:
                pass
        return outer

    # ================================================================ UPDATES
    def _build_update_bar(self, parent: tk.Misc) -> None:
        bar = tk.Frame(parent, bg=ACCENT_SOFT, padx=28, pady=8)
        self.update_bar = bar
        self.update_bar_text = tk.StringVar(value="")
        self._update_dismissed = False
        label(bar, textvariable=self.update_bar_text, bg=ACCENT_SOFT, fg=ACCENT_PRESSED, size=10, weight="bold").pack(side="left")
        close = label(bar, "×", bg=ACCENT_SOFT, fg=ACCENT_PRESSED, size=14, cursor="hand2")
        close.pack(side="right", padx=(12, 0))
        close.bind("<Button-1>", lambda _e: (setattr(self, "_update_dismissed", True), self.refresh_update_state()))
        ttk.Button(bar, text=self.t("What's new & update", "Що нового й оновлення"), style="Accent.TButton",
                   command=lambda: self.open_update_dialog(self._latest_update())).pack(side="right")

    def _latest_update(self) -> Optional[dict]:
        st = self.app._update_state()
        latest = st.get("latest") or {}
        ver = str(latest.get("version") or "")
        if ver and self.m.is_newer_version(ver, self.m.APP_VERSION):
            return latest
        return None

    def refresh_update_state(self) -> None:
        st = self.app._update_state()
        latest = self._latest_update()
        badge = getattr(self.app, "set_update_badge", None)
        if badge is not None:
            badge(latest["version"] if latest and latest.get("version") != st.get("skipped_version") else "")
        if latest and latest.get("version") != st.get("skipped_version") and not self._update_dismissed:
            self.update_bar_text.set(self.t(f"Price Monitor {latest['version']} is available.", f"Доступна нова версія Price Monitor {latest['version']}."))
            self.update_bar.grid(row=1, column=0, sticky="ew")
        else:
            self.update_bar.grid_remove()
        if not hasattr(self, "update_status_var"):
            return
        if latest:
            text = self.t(f"Version {latest['version']} is available", f"Доступна версія {latest['version']}")
        elif st.get("last_check"):
            text = self.t(f"Up to date · checked {self.when(st['last_check'])}", f"Актуальна · перевірено {self.when(st['last_check'])}")
        else:
            text = self.t("Not checked yet", "Ще не перевірялось")
        if st.get("last_error"):
            text += self.t(f" · last attempt failed: {st['last_error']}", f" · остання спроба невдала: {st['last_error']}")
        self.update_status_var.set(text)

    def maybe_popup_update(self) -> None:
        """Open "What's new" by itself once per new version (not for skipped versions)."""
        latest = self._latest_update()
        st = self.app._update_state()
        if not latest or latest.get("version") in (st.get("skipped_version"), st.get("popped_version")):
            return
        if bool(self.app.current_settings().get("update_auto_install", False)) and self.m.IS_FROZEN:
            return  # it installs itself; a dialog would only be closed by the restart
        st["popped_version"] = latest["version"]
        self.app._save_update_state(st)
        self.open_update_dialog(latest)

    def open_update_dialog(self, info: Optional[dict] = None) -> None:
        app, m = self.app, self.m
        old = getattr(self, "_update_win", None)
        if old is not None and old.winfo_exists():
            old.deiconify()
            old.lift()
            return
        win = tk.Toplevel(app.root)
        self._update_win = win
        win.title(self.t("Price Monitor updates", "Оновлення Price Monitor"))
        if app._window_visible():
            win.transient(app.root)
        else:
            # The main window is in the tray: show the dialog on its own, briefly on top.
            win.attributes("-topmost", True)
            win.after(800, lambda: win.winfo_exists() and win.attributes("-topmost", False))
        win.configure(bg=BG)
        win.geometry(f"{px(780)}x{px(580)}")
        win.minsize(px(720), px(440))
        m.set_tk_window_icon(win)
        body = tk.Frame(win, bg=BG, padx=24, pady=20)
        body.pack(fill="both", expand=True)
        title = tk.StringVar(value=self.t("Checking for updates…", "Перевірка оновлень…"))
        sub = tk.StringVar(value=self.t(f"Installed version: {m.APP_VERSION}", f"Встановлена версія: {m.APP_VERSION}"))
        label(body, textvariable=title, bg=BG, size=16, weight="bold", font=DISPLAY).pack(anchor="w")
        label(body, textvariable=sub, bg=BG, fg=MUTED, size=10).pack(anchor="w", pady=(2, 12))
        notes_box = card(body)
        notes_box.pack(fill="both", expand=True)
        label(notes_box, self.t("What's new", "Що нового"), size=10, weight="bold").pack(anchor="w", padx=16, pady=(12, 4))
        notes = tk.Text(notes_box, wrap="word", bd=0, relief="flat", bg=SURFACE, fg=TEXT, font=(FONT, 10), padx=16, pady=2, height=12,
                        highlightthickness=0, cursor="arrow")
        notes.pack(fill="both", expand=True, pady=(0, 12))
        notes.configure(state="disabled")
        status = tk.StringVar(value="")
        status_lbl = label(body, textvariable=status, bg=BG, fg=MUTED, size=9, wrap=600)
        status_lbl.pack(anchor="w", pady=(10, 0))
        prog = ttk.Progressbar(body, mode="determinate", maximum=100)
        btns = tk.Frame(body, bg=BG)
        btns.pack(fill="x", side="bottom", pady=(14, 0))
        state: dict[str, Any] = {"info": None, "busy": False, "cancel": False, "pct": -1}

        def set_notes(text: str) -> None:
            notes.configure(state="normal")
            notes.delete("1.0", "end")
            notes.insert("1.0", text)
            notes.configure(state="disabled")

        def alive() -> bool:
            try:
                return bool(win.winfo_exists())
            except tk.TclError:
                return False

        def show(found: Optional[dict], available: bool) -> None:
            if not alive():
                return
            state["info"] = found
            if found is None:
                return
            published = self.when(found.get("published_at", "").replace("T", " ").replace("Z", " +0000")) if found.get("published_at") else ""
            if available:
                title.set(self.t(f"Version {found['version']} is available", f"Доступна версія {found['version']}"))
                sub.set(self.t(f"Installed {m.APP_VERSION} · new {found['version']}" + (f" · published {published}" if published else ""),
                               f"Встановлено {m.APP_VERSION} · нова {found['version']}" + (f" · опубліковано {published}" if published else "")))
                b_update.pack(side="right")
                b_skip.pack(side="right", padx=(0, 8))
                if not m.IS_FROZEN:
                    status.set(self.t("Running from source: “Update now” opens the download page.", "Запуск із вихідного коду: «Оновити зараз» відкриє сторінку завантаження."))
            else:
                title.set(self.t("You're up to date", "Встановлено актуальну версію"))
                sub.set(self.t(f"Installed {m.APP_VERSION} · latest release {found['version']}", f"Встановлено {m.APP_VERSION} · остання версія {found['version']}"))
                b_update.pack_forget()
                b_skip.pack_forget()
            set_notes(m.pm_update.notes_to_text(found.get("notes", "")) or "—")

        def fail(err: Exception) -> None:
            if not alive():
                return
            title.set(self.t("Couldn't check for updates", "Не вдалося перевірити оновлення"))
            status.set(str(err))
            set_notes(self.t("Check your internet connection and try again, or open the release page.", "Перевір з’єднання з інтернетом і спробуй ще раз або відкрий сторінку релізів."))

        def run_check() -> None:
            title.set(self.t("Checking for updates…", "Перевірка оновлень…"))
            status.set("")

            def work():
                try:
                    found, available = app.check_for_updates(manual=True)
                    app.ui_queue.put(("ui_call", lambda: show(found, available)))
                except Exception as e:
                    app.ui_queue.put(("ui_call", lambda e=e: fail(e)))
            threading.Thread(target=work, name="update-check-ui", daemon=True).start()

        def set_busy(busy: bool) -> None:
            state["busy"] = busy
            for b in (b_update, b_skip, b_check):
                b.state(["disabled"] if busy else ["!disabled"])
            if busy:
                prog.pack(fill="x", pady=(6, 0), before=btns)
            else:
                prog.pack_forget()

        def do_update() -> None:
            found = state["info"]
            if not found:
                return
            if not m.IS_FROZEN:
                webbrowser.open(found.get("html_url") or m.pm_update.RELEASES_PAGE)
                return
            if not app.ask_yes_no(self.t("Price Monitor will download the new version, check it, close and start again.\n\nYour products, price history and settings are kept, and a backup is made first.",
                                         "Price Monitor завантажить нову версію, перевірить її, закриється й запуститься знову.\n\nТовари, історія цін і налаштування зберігаються, спершу буде створено резервну копію."), parent=win):
                return
            set_busy(True)
            status.set(self.t("Downloading…", "Завантаження…"))

            def progress(done: int, total: int) -> None:
                pct = int(done * 100 / total) if total else 0
                if pct != state["pct"]:
                    state["pct"] = pct
                    app.ui_queue.put(("ui_call", lambda: alive() and (prog.configure(value=pct), status.set(self.t(
                        f"Downloading… {done / 1048576:.1f} of {total / 1048576:.1f} MB", f"Завантаження… {done / 1048576:.1f} з {total / 1048576:.1f} МБ")))))

            def work():
                try:
                    path = m.pm_update.download_update(found, m.UPDATE_DOWNLOAD_DIR, m.APP_VERSION, progress, lambda: state["cancel"])
                    if state["cancel"]:
                        return  # the window was closed while the last bytes were arriving
                    if app.check_lock.locked():
                        app.ui_queue.put(("ui_call", lambda: alive() and status.set(self.t("Waiting for the current price check to stop…", "Очікування завершення поточної перевірки…"))))
                        app.request_stop_check()
                        deadline = time.time() + 120
                        while app.check_lock.locked() and time.time() < deadline and not state["cancel"]:
                            time.sleep(1)
                        if state["cancel"]:
                            return
                        if app.check_lock.locked():
                            raise RuntimeError(self.t("a price check is still running, try again in a few minutes", "перевірка цін ще триває, спробуй за кілька хвилин"))
                    app.ui_queue.put(("ui_call", lambda: alive() and status.set(self.t("Verified. Installing and restarting…", "Перевірено. Встановлення й перезапуск…"))))
                    app.install_downloaded_update(path, found)
                except Exception as e:
                    m.log(f"Update install failed: {e}")
                    app.ui_queue.put(("ui_call", lambda e=e: alive() and (set_busy(False), status.set(self.t(f"Update failed: {e}", f"Оновлення не вдалося: {e}")))))
            threading.Thread(target=work, name="update-install", daemon=True).start()

        def skip() -> None:
            found = state["info"]
            if found:
                st = app._update_state()
                st["skipped_version"] = found["version"]
                app._save_update_state(st)
                self.refresh_update_state()
            win.destroy()

        def close() -> None:
            state["cancel"] = True
            win.destroy()

        b_close = ttk.Button(btns, text=self.t("Close", "Закрити"), command=close)
        b_close.pack(side="right", padx=(8, 0))
        b_update = ttk.Button(btns, text=self.t("Update now", "Оновити зараз"), style="Accent.TButton", command=do_update)
        b_skip = ttk.Button(btns, text=self.t("Skip this version", "Пропустити цю версію"), command=skip)
        b_check = ttk.Button(btns, text=self.t("Check again", "Перевірити ще раз"), command=run_check)
        b_check.pack(side="left")
        ttk.Button(btns, text=self.t("Release page", "Сторінка релізів"), style="PageLink.TButton",
                   command=lambda: webbrowser.open((state["info"] or {}).get("html_url") or m.pm_update.RELEASES_PAGE)).pack(side="left", padx=(12, 0))
        win.protocol("WM_DELETE_WINDOW", close)
        if m.pm_update is None:
            fail(RuntimeError(self.t("The updater is not included in this build.", "Модуль оновлення відсутній у цій збірці.")))
        elif info:
            show(info, True)
        else:
            run_check()

    def _build_updates_card(self, parent: tk.Misc) -> None:
        app, m = self.app, self.m
        v = app.vars
        body = self._settings_card(parent, self.t("App updates", "Оновлення програми"))
        top = tk.Frame(body, bg=SURFACE)
        top.pack(fill="x")
        txt = tk.Frame(top, bg=SURFACE)
        txt.pack(side="left", fill="x", expand=True)
        label(txt, f"{self.t('Version', 'Версія')} {m.APP_VERSION}", size=10, weight="bold").pack(anchor="w")
        self.update_status_var = tk.StringVar(value="")
        label(txt, textvariable=self.update_status_var, fg=MUTED, size=9, wrap=300).pack(anchor="w")
        ttk.Button(top, text=self.t("Check now", "Перевірити"), command=lambda: self.open_update_dialog()).pack(side="right", anchor="n")
        self._divider(body)
        freq_row = tk.Frame(body, bg=SURFACE)
        freq_row.pack(fill="x")
        label(freq_row, self.t("Check for updates", "Перевіряти оновлення"), size=10).pack(side="left")
        seg = Segmented(freq_row, [("daily", self.t("Every day", "Щодня")), ("weekly", self.t("Every week", "Щотижня")), ("off", self.t("Off", "Вимк."))],
                        lambda k: v["update_check_frequency"].set(k), bg=HOVER, outer_bg=SURFACE, value=v["update_check_frequency"].get())
        seg.pack(side="right")
        v["update_check_frequency"].trace_add("write", lambda *_: seg.select(v["update_check_frequency"].get()))
        self._toggle_row(body, self.t("Install updates automatically", "Встановлювати оновлення автоматично"), v["update_auto_install"],
                         self.t("Downloads from GitHub, verifies the file and restarts the app when no price check is running.",
                                "Завантажує з GitHub, перевіряє файл і перезапускає програму, коли немає перевірки цін."))
        label(body, self.t("Updates come from github.com/eclectique/PriceMonitor. Your data is backed up before installing.",
                           "Оновлення надходять з github.com/eclectique/PriceMonitor. Перед встановленням дані копіюються."), fg=MUTED, size=9, wrap=400).pack(anchor="w", pady=(6, 0))
        self.refresh_update_state()

    def _settings_card(self, parent: tk.Misc, title: str, toggle: Optional[tk.BooleanVar] = None, sub: str = "") -> tk.Frame:
        box = card(parent)
        box.pack(fill="x", pady=(0, 14))
        head = tk.Frame(box, bg=SURFACE)
        head.pack(fill="x", padx=18, pady=(14, 6))
        label(head, title, size=11, weight="bold").pack(side="left")
        if toggle is not None:
            ToggleSwitch(head, toggle).pack(side="right")
        body = tk.Frame(box, bg=SURFACE)
        body.pack(fill="x", padx=18, pady=(0, 14))
        if sub:
            label(body, sub, fg=MUTED, size=9).pack(anchor="w", pady=(0, 6))
        return body

    def _divider(self, parent: tk.Misc) -> None:
        tk.Frame(parent, bg=DIVIDER, height=1).pack(fill="x", pady=10)

    def _toggle_row(self, parent: tk.Misc, text: str, var: tk.BooleanVar, sub: str = "") -> None:
        row = tk.Frame(parent, bg=SURFACE)
        row.pack(fill="x", pady=4)
        ToggleSwitch(row, var).pack(side="right", anchor="n", padx=(12, 0))
        txt = tk.Frame(row, bg=SURFACE)
        txt.pack(side="left", fill="x", expand=True)
        lbl = label(txt, text, size=10, wrap=360)
        lbl.pack(anchor="w")
        lbl.bind("<Button-1>", lambda _e: var.set(not bool(var.get())))
        if sub:
            label(txt, sub, fg=MUTED, size=9, wrap=360).pack(anchor="w")

    def _sentence(self, parent: tk.Misc, parts: list) -> None:
        row = tk.Frame(parent, bg=SURFACE)
        row.pack(fill="x", pady=4)
        for part in parts:
            if isinstance(part, str):
                label(row, part, size=10).pack(side="left", padx=(0, 6))
            else:
                kind, var, width = part
                if kind == "spin":
                    w = ttk.Spinbox(row, from_=1, to=20, width=width, textvariable=var, justify="center")
                else:
                    w = ttk.Entry(row, width=width, textvariable=var, justify="center")
                w.pack(side="left", padx=(0, 6))

    def _link_row(self, parent: tk.Misc, title: str, sub: str, command: Callable) -> None:
        row = tk.Frame(parent, bg=SURFACE, cursor="hand2", pady=8)
        row.pack(fill="x")
        tk.Frame(parent, bg=DIVIDER, height=1).pack(fill="x")
        txt = tk.Frame(row, bg=SURFACE, cursor="hand2")
        txt.pack(side="left", fill="x", expand=True)
        t1 = label(txt, title, size=10, cursor="hand2")
        t1.pack(anchor="w")
        t2 = label(txt, sub, fg=MUTED, size=9, cursor="hand2")
        t2.pack(anchor="w")
        arrow = label(row, "›", fg=MUTED, size=14, cursor="hand2")
        arrow.pack(side="right")
        widgets = (row, txt, t1, t2, arrow)
        for w in widgets:
            w.bind("<Button-1>", lambda _e: command())
            w.bind("<Enter>", lambda _e: [x.configure(bg=SURFACE_ALT) for x in widgets])
            w.bind("<Leave>", lambda _e: [x.configure(bg=SURFACE) for x in widgets])


def _rounded_rect(canvas: tk.Canvas, x0, y0, x1, y1, r, **kw):
    points = [x0 + r, y0, x1 - r, y0, x1, y0, x1, y0 + r, x1, y1 - r, x1, y1, x1 - r, y1, x0 + r, y1, x0, y1, x0, y1 - r, x0, y0 + r, x0, y0]
    return canvas.create_polygon(points, smooth=True, **kw)
