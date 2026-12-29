"""Desktop UI for Price Monitor (v3.1): theme, small widgets and the main window.

The window is a sidebar plus four pages (Products, Product details, Alerts &
activity, Settings).  All monitoring, persistence and Telegram logic stays in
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
BG = "#F4F5F7"
SURFACE = "#FFFFFF"
SURFACE_ALT = "#FAFBFC"
BORDER = "#E3E5EA"
DIVIDER = "#ECEEF1"
CONTROL_BORDER = "#D5D8DE"
TEXT = "#16181D"
TEXT_2 = "#3D4350"
MUTED = "#5B6270"
ACCENT = "#2563EB"
ACCENT_HOVER = "#1D4ED8"
ACCENT_PRESSED = "#1E40AF"
ACCENT_SOFT = "#EEF2FF"
ACCENT_SOFT_HOVER = "#E0E7FF"
SELECT = "#E3EBFD"
GOOD = "#15803D"
GOOD_SOFT = "#E8F5EC"
GOOD_DOT = "#16A34A"
WARN = "#9A3412"
WARN_SOFT = "#FFF4E5"
WARN_DOT = "#EA7A1A"
BAD = "#B91C1C"
BAD_SOFT = "#FDECEC"
SIDEBAR = "#14161B"
SIDEBAR_HOVER = "#1C1F26"
SIDEBAR_ACTIVE = "#262A33"
SIDEBAR_TEXT = "#C9CED8"
SIDEBAR_MUTED = "#A3A9B6"
SIDEBAR_CARD = "#1E2128"
SIDEBAR_BORDER = "#2C313B"
LOG_BG = "#111318"
LOG_FG = "#D7DCE5"
SOURCE_COLORS = {"hotline": "#2563EB", "ekatalog": "#EA7A1A"}
SOURCE_CHIPS = {"hotline": ("#EEF2FF", "#1D4ED8"), "ekatalog": ("#FFF4E5", "#9A3412")}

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

    # Buttons: neutral, accent (primary), soft (secondary emphasis), danger, link.
    s.configure("TButton", background=SURFACE, foreground=TEXT, bordercolor=CONTROL_BORDER, lightcolor=SURFACE,
                darkcolor=SURFACE, padding=(12, 6), relief="solid", borderwidth=1, focusthickness=1, focuscolor=SURFACE)
    s.map("TButton", background=[("disabled", SURFACE_ALT), ("pressed", "#E7E9ED"), ("active", "#F1F2F4")],
          foreground=[("disabled", "#9AA0AB")], bordercolor=[("focus", ACCENT), ("active", "#C3C7CE")],
          lightcolor=[("pressed", "#E7E9ED"), ("active", "#F1F2F4")], darkcolor=[("pressed", "#E7E9ED"), ("active", "#F1F2F4")])
    s.configure("Accent.TButton", background=ACCENT, foreground="#FFFFFF", bordercolor=ACCENT, lightcolor=ACCENT,
                darkcolor=ACCENT, font=(FONT, 10, "bold"), padding=(14, 6))
    s.map("Accent.TButton", background=[("pressed", ACCENT_PRESSED), ("active", ACCENT_HOVER)],
          bordercolor=[("pressed", ACCENT_PRESSED), ("active", ACCENT_HOVER)],
          lightcolor=[("pressed", ACCENT_PRESSED), ("active", ACCENT_HOVER)], darkcolor=[("pressed", ACCENT_PRESSED), ("active", ACCENT_HOVER)])
    s.configure("Soft.TButton", background=ACCENT_SOFT, foreground=ACCENT_HOVER, bordercolor=ACCENT_SOFT,
                lightcolor=ACCENT_SOFT, darkcolor=ACCENT_SOFT, font=(FONT, 10, "bold"))
    s.map("Soft.TButton", background=[("pressed", "#C7D2FE"), ("active", ACCENT_SOFT_HOVER)],
          bordercolor=[("active", ACCENT_SOFT_HOVER)], lightcolor=[("active", ACCENT_SOFT_HOVER)], darkcolor=[("active", ACCENT_SOFT_HOVER)])
    s.configure("Danger.TButton", foreground=BAD)
    s.configure("Link.TButton", background=SURFACE, foreground=ACCENT_HOVER, bordercolor=SURFACE, lightcolor=SURFACE,
                darkcolor=SURFACE, padding=(4, 2), relief="flat", font=(FONT, 10, "bold"))
    s.map("Link.TButton", foreground=[("active", ACCENT_PRESSED)], background=[("active", SURFACE)],
          bordercolor=[("focus", SURFACE)])
    s.configure("PageLink.TButton", background=BG, foreground=MUTED, bordercolor=BG, lightcolor=BG, darkcolor=BG,
                padding=(0, 2), relief="flat", font=(FONT, 10, "bold"))
    s.map("PageLink.TButton", foreground=[("active", TEXT)], background=[("active", BG)], bordercolor=[("focus", BG)])

    # Text inputs.
    for widget in ("TEntry", "TSpinbox", "TCombobox"):
        s.configure(widget, fieldbackground=SURFACE, background=SURFACE, foreground=TEXT, bordercolor=CONTROL_BORDER,
                    lightcolor=SURFACE, darkcolor=SURFACE, padding=(8, 5), arrowsize=13)
        s.map(widget, bordercolor=[("focus", ACCENT)], lightcolor=[("focus", ACCENT)], darkcolor=[("focus", ACCENT)],
              fieldbackground=[("readonly", SURFACE), ("disabled", SURFACE_ALT)], foreground=[("disabled", "#9AA0AB")],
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
    s.map("Treeview.Heading", background=[("active", "#F1F2F4")], lightcolor=[("active", "#F1F2F4")], darkcolor=[("active", "#F1F2F4")])
    s.configure("Products.Treeview", rowheight=44)
    s.configure("Activity.Treeview", rowheight=40)
    s.layout("Treeview", [("Treeview.treearea", {"sticky": "nswe"})])

    # Scrollbars: thin, low-contrast.
    for orient in ("Vertical", "Horizontal"):
        s.configure(f"{orient}.TScrollbar", background="#D5D8DE", troughcolor=SURFACE, bordercolor=SURFACE,
                    lightcolor="#D5D8DE", darkcolor="#D5D8DE", arrowcolor=MUTED, gripcount=0, arrowsize=12)
        s.map(f"{orient}.TScrollbar", background=[("active", "#B8BDC6")])

    # Remaining widgets used by secondary windows.
    s.configure("TLabelframe", background=BG, bordercolor=BORDER, lightcolor=BG, darkcolor=BG, relief="solid")
    s.configure("TLabelframe.Label", background=BG, foreground=TEXT_2, font=(FONT, 10, "bold"))
    s.configure("TNotebook", background=BG, bordercolor=BORDER, tabmargins=(0, 4, 0, 0))
    s.configure("TNotebook.Tab", background="#E7E9ED", foreground=TEXT_2, padding=(14, 6), bordercolor=BORDER)
    s.map("TNotebook.Tab", background=[("selected", SURFACE)], foreground=[("selected", TEXT)])
    s.configure("TPanedwindow", background=BG)
    s.configure("Sash", sashthickness=6, gripcount=0, background=BG)
    s.configure("TSeparator", background=DIVIDER)


# ---------------------------------------------------------------- widgets
def card(parent: tk.Misc, **grid_or_pack) -> tk.Frame:
    return tk.Frame(parent, bg=SURFACE, highlightthickness=1, highlightbackground=BORDER, highlightcolor=BORDER, bd=0)


def label(parent: tk.Misc, text: str = "", *, bg: str = SURFACE, fg: str = TEXT, size: int = 10, weight: str = "normal",
          font: Optional[str] = None, textvariable=None, wrap: int = 0, justify: str = "left", **kw) -> tk.Label:
    opts: dict[str, Any] = dict(bg=bg, fg=fg, font=(font or FONT, size, weight), anchor="w", justify=justify, bd=0)
    if textvariable is not None:
        opts["textvariable"] = textvariable
    else:
        opts["text"] = text
    if wrap:
        opts["wraplength"] = wrap
    opts.update(kw)
    return tk.Label(parent, **opts)


def chip(parent: tk.Misc, text: str, bg: str = "#F1F2F4", fg: str = TEXT_2, size: int = 9) -> tk.Label:
    return tk.Label(parent, text=text, bg=bg, fg=fg, font=(FONT, size, "bold"), padx=8, pady=2, bd=0)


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
            d.rounded_rectangle([0, 0, w * sc - 1, h * sc - 1], radius=h * sc / 2, outline=_rgb("#BFD0FB"), width=2 * sc)
        track = (ACCENT_HOVER if hover else ACCENT) if on else ("#AEB4BE" if hover else "#C3C8D0")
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
        d.rounded_rectangle(rect, radius=4 * sc, fill=_rgb("#F1F2F4"), outline=_rgb("#D5D9E0"), width=int(edge))
    elif state.startswith("on"):
        d.rounded_rectangle(rect, radius=4 * sc, fill=_rgb(ACCENT_HOVER if hover else ACCENT))
        d.line([(3.8 * sc, 8.3 * sc), (6.7 * sc, 11.2 * sc), (12.3 * sc, 5.0 * sc)], fill=(255, 255, 255, 255), width=int(2 * sc), joint="curve")
    else:
        d.rounded_rectangle(rect, radius=4 * sc, fill=(255, 255, 255, 255), outline=_rgb(ACCENT if hover else CONTROL_BORDER), width=int(edge))
    photo = ImageTk.PhotoImage(img.resize(out, Image.LANCZOS))
    _IMAGE_CACHE[key] = photo
    return photo


def logo_image(size: int, bg: str) -> Any:
    if Image is None:
        return None
    return _aa_image(("logo", size, bg), (size, size), bg,
                     lambda d, sc: d.rounded_rectangle([0, 0, size * sc - 1, size * sc - 1], radius=10 * sc, fill=_rgb(ACCENT)))


def nice_ticks(lo: float, hi: float, count: int = 4) -> list[float]:
    """Round axis values (e.g. 44 000, 46 000 …) that cover lo..hi."""
    span = max(hi - lo, 1.0)
    raw = span / max(count, 1)
    mag = 10 ** math.floor(math.log10(raw))
    step = mag
    for f in (1, 2, 2.5, 5, 10):
        step = f * mag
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
                       series: list[tuple[str, list[tuple[float, float]]]], as_photo: bool = True) -> Any:
    """Anti-aliased chart body (grid, soft gradient areas, smooth lines) as a Tk image.

    Drawn at 2x and box-reduced; text labels are added by the caller on the canvas.
    """
    try:
        sc = 2
        size = (w * sc, h * sc)
        x0, y0, x1, y1 = (v * sc for v in plot)
        bg = _rgb(SURFACE)
        img = Image.new("RGB", size, bg)
        top = max(int(y0) - 12 * sc, 0)  # nothing is drawn above the plot, so masks start there
        band = (size[0], size[1] - top)
        # Vertical fade (18% at the top of the plot to 0 at the bottom), built as one column.
        fade = Image.new("L", (1, band[1]), 0)
        fade.paste(Image.linear_gradient("L").resize((1, max(int(y1 - y0), 1))).point(lambda v: int((255 - v) * 0.18)), (0, int(y0) - top))
        curves = [(_rgb(colour), [(x * sc, y * sc) for x, y in monotone_curve(pts)]) for colour, pts in series if pts]
        # Soft areas under each line. A later (upper) series replaces the area below it
        # instead of tinting it, so the colours never mix into grey.
        for rgb, curve in curves:
            if len(curve) < 2:
                continue
            mask = Image.new("L", band, 0)
            ImageDraw.Draw(mask).polygon([(x, y - top) for x, y in curve] + [(curve[-1][0], y1 - top), (curve[0][0], y1 - top)], fill=255)
            tint = Image.composite(Image.new("RGB", fade.size, rgb), Image.new("RGB", fade.size, bg), fade).resize(band, Image.NEAREST)
            img.paste(tint, (0, top), mask)
        d = ImageDraw.Draw(img)
        for y in tick_ys:
            d.line([(x0, y * sc), (x1, y * sc)], fill=_rgb(DIVIDER), width=sc)
        for rgb, curve in curves:
            if len(curve) >= 2:
                lw = int(2.4 * UI_SCALE * sc)
                d.line(curve, fill=rgb, width=lw, joint="curve")
                for cx, cy in (curve[0], curve[-1]):
                    d.ellipse([cx - lw / 2, cy - lw / 2, cx + lw / 2, cy + lw / 2], fill=rgb)
        for rgb, curve in curves:
            ex, ey = curve[-1]
            r = 5 * UI_SCALE * sc
            d.ellipse([ex - r, ey - r, ex + r, ey + r], fill=(255, 255, 255))
            r2 = 3.4 * UI_SCALE * sc
            d.ellipse([ex - r2, ey - r2, ex + r2, ey + r2], fill=rgb)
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
        track = ACCENT if on else "#C3C7CE"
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
                 bg: str = "#E7E9ED", outer_bg: str = BG, value: Optional[str] = None):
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


class ScrollFrame(tk.Frame):
    """Vertically scrolling container; put content into ``.inner``."""

    def __init__(self, parent: tk.Misc, bg: str = BG):
        super().__init__(parent, bg=bg)
        self.canvas = tk.Canvas(self, bg=bg, highlightthickness=0, bd=0)
        self.vsb = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview)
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
        self.detail_pid: Optional[str] = None
        self.chart_days = 30
        self._hist_key: Any = None
        self._hist_by_target: dict[str, list[tuple[float, int, str, str]]] = {}
        self._activity_rows: dict[str, dict] = {}
        self._activity_mode = "alerts"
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
            "details": self._build_details,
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
        for name in ("details", "settings", "activity"):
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
        nav_key = "products" if name == "details" else name
        for key, item in self.nav_items.items():
            item["set_active"](key == nav_key)
        self._update_unsaved()
        if name == "activity":
            self.refresh_activity()
        elif name == "details":
            self.refresh_details()
        elif name == "products":
            self.refresh_products()

    # -- sidebar -------------------------------------------------------------
    def _build_sidebar(self, parent: tk.Misc) -> None:
        app = self.app
        sb = tk.Frame(parent, bg=SIDEBAR, width=224)
        sb.grid(row=0, column=0, sticky="ns")
        sb.pack_propagate(False)

        brand = tk.Frame(sb, bg=SIDEBAR)
        brand.pack(fill="x", padx=18, pady=(20, 24))
        logo = tk.Canvas(brand, width=36, height=36, bg=SIDEBAR, highlightthickness=0)
        logo.pack(side="left")
        logo_img = logo_image(36, SIDEBAR)
        if logo_img is not None:
            logo.create_image(0, 0, image=logo_img, anchor="nw")
        else:
            _rounded_rect(logo, 0, 0, 36, 36, 10, fill=ACCENT)
        logo.create_text(px(18), px(18), text=icon("tag"), fill="#FFFFFF", font=icon_font(15))
        names = tk.Frame(brand, bg=SIDEBAR)
        names.pack(side="left", padx=(10, 0))
        label(names, "Price Monitor", bg=SIDEBAR, fg="#FFFFFF", size=12, weight="bold", font=DISPLAY).pack(anchor="w")
        label(names, "Hotline · E-Katalog", bg=SIDEBAR, fg=SIDEBAR_MUTED, size=9).pack(anchor="w")

        nav = tk.Frame(sb, bg=SIDEBAR)
        nav.pack(fill="x", padx=10)
        self.nav_items: dict[str, dict] = {}
        self.nav_count_var = tk.StringVar(value="")
        for key, ic, en, uk in (
            ("products", "products", "Products", "Товари"),
            ("activity", "bell", "Alerts & activity", "Сповіщення й журнал"),
            ("settings", "settings", "Settings", "Налаштування"),
        ):
            self.nav_items[key] = self._nav_item(nav, key, ic, self.t(en, uk), self.nav_count_var if key == "products" else None)

        footer = tk.Frame(sb, bg=SIDEBAR)
        footer.pack(side="bottom", fill="x", padx=18, pady=(10, 16))
        label(footer, f"{self.t('Version', 'Версія')} {self.m.APP_VERSION}", bg=SIDEBAR, fg=SIDEBAR_MUTED, size=9).pack(side="left")
        quit_lbl = label(footer, self.t("Quit", "Вийти"), bg=SIDEBAR, fg=SIDEBAR_MUTED, size=9, cursor="hand2")
        quit_lbl.pack(side="right")
        quit_lbl.bind("<Button-1>", lambda _e: app.on_exit())
        quit_lbl.bind("<Enter>", lambda _e: quit_lbl.configure(fg="#FFFFFF"))
        quit_lbl.bind("<Leave>", lambda _e: quit_lbl.configure(fg=SIDEBAR_MUTED))

        status = tk.Frame(sb, bg=SIDEBAR_CARD, highlightthickness=1, highlightbackground=SIDEBAR_BORDER, padx=14, pady=12)
        status.pack(side="bottom", fill="x", padx=12)
        head = tk.Frame(status, bg=SIDEBAR_CARD)
        head.pack(fill="x")
        self.status_dot = tk.Canvas(head, width=10, height=10, bg=SIDEBAR_CARD, highlightthickness=0)
        self.status_dot.pack(side="left", pady=(2, 0))
        self.monitor_title_var = tk.StringVar(value="")
        label(head, textvariable=self.monitor_title_var, bg=SIDEBAR_CARD, fg="#FFFFFF", size=10, weight="bold").pack(side="left", padx=(8, 0))
        label(status, textvariable=app.status_var, bg=SIDEBAR_CARD, fg=SIDEBAR_TEXT, size=9, wrap=160).pack(fill="x", pady=(6, 0))
        self.next_line_var = tk.StringVar(value="")
        self.last_line_var = tk.StringVar(value="")
        label(status, textvariable=self.next_line_var, bg=SIDEBAR_CARD, fg=SIDEBAR_TEXT, size=9, wrap=160).pack(fill="x", pady=(4, 0))
        label(status, textvariable=self.last_line_var, bg=SIDEBAR_CARD, fg=SIDEBAR_MUTED, size=9, wrap=160).pack(fill="x", pady=(2, 0))
        app.status_var.trace_add("write", lambda *_: self._update_status_card())
        app.next_var.trace_add("write", lambda *_: self._update_status_card())
        app.last_var.trace_add("write", lambda *_: self._update_status_card())
        self._update_status_card()

    def _nav_item(self, parent, key, ic, text, count_var=None) -> dict:
        row = tk.Frame(parent, bg=SIDEBAR, cursor="hand2", padx=12, pady=9)
        row.pack(fill="x", pady=1)
        ic_lbl = tk.Label(row, text=icon(ic), bg=SIDEBAR, fg=SIDEBAR_TEXT, font=icon_font(12), cursor="hand2", width=2, anchor="w")
        ic_lbl.pack(side="left")
        tx = tk.Label(row, text=text, bg=SIDEBAR, fg=SIDEBAR_TEXT, font=(FONT, 10), cursor="hand2", anchor="w")
        tx.pack(side="left", padx=(8, 0))
        widgets = [row, ic_lbl, tx]
        badge = None
        if count_var is not None:
            badge = tk.Label(row, textvariable=count_var, bg="#3A3F4B", fg="#E5E7EB", font=(FONT, 8, "bold"), padx=7, pady=0)
            badge.pack(side="right")
        state = {"active": False}

        def paint(hover=False):
            bg = SIDEBAR_ACTIVE if state["active"] else (SIDEBAR_HOVER if hover else SIDEBAR)
            fg = "#FFFFFF" if state["active"] else SIDEBAR_TEXT
            for w in widgets:
                w.configure(bg=bg)
            ic_lbl.configure(fg=fg)
            tx.configure(fg=fg, font=(FONT, 10, "bold" if state["active"] else "normal"))

        def set_active(active: bool):
            state["active"] = active
            paint()

        for w in widgets + ([badge] if badge else []):
            w.bind("<Button-1>", lambda _e, k=key: self.show_page(k))
            w.bind("<Enter>", lambda _e: paint(True))
            w.bind("<Leave>", lambda _e: paint(False))
        return {"set_active": set_active}

    def _update_status_card(self) -> None:
        app = self.app
        status = str(app.status_var.get() if app.status_var is not None else "")
        products = [p for p in app.products_data if p.get("enabled", True)]
        checking = status.lower().startswith(("checking", "перевір", "queued", "у черзі", "stopping", "зупиняю"))
        failed = status.lower().startswith(("error", "помилка"))
        if checking:
            title, colour = self.t("Checking prices…", "Перевірка цін…"), WARN_DOT
        elif products and failed:
            title, colour = self.t("Last check failed", "Остання перевірка невдала"), WARN_DOT
        elif products:
            title, colour = self.t("Monitoring is on", "Моніторинг увімкнено"), "#34D399"
        else:
            title, colour = self.t("Nothing to monitor", "Немає товарів для перевірки"), SIDEBAR_MUTED
        self.monitor_title_var.set(title)
        try:
            self.status_dot.delete("all")
            img = dot_image(colour, SIDEBAR_CARD)
            if img is not None:
                self.status_dot.create_image(0, 0, image=img, anchor="nw")
            else:
                self.status_dot.create_oval(1, 1, 9, 9, fill=colour, outline=colour)
        except tk.TclError:
            pass
        nxt = str(app.next_var.get() if app.next_var is not None else "—")
        self.next_line_var.set(self.t(f"Next check in {nxt}", f"Наступна перевірка через {nxt}") if nxt not in ("", "—") else self.t("Next check: not scheduled", "Наступна перевірка: не заплановано"))
        last = str(app.last_var.get() if app.last_var is not None else "—")
        self.last_line_var.set(self.t(f"Last success: {self.when(last)}", f"Останній успіх: {self.when(last)}"))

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

    def _card_title(self, parent: tk.Misc, text: str, sub: str = "") -> tk.Frame:
        row = tk.Frame(parent, bg=SURFACE)
        row.pack(fill="x", padx=18, pady=(14, 8))
        label(row, text, size=11, weight="bold").pack(side="left")
        if sub:
            label(row, sub, fg=MUTED, size=9).pack(side="left", padx=(10, 0))
        return row

    # ================================================================ PRODUCTS
    def _build_products(self, parent: tk.Misc) -> tk.Frame:
        app = self.app
        page = self._page(parent)
        actions = self._header(page, self.t("Products", "Товари"), self.t(
            "The lowest prices from Hotline.ua and E-Katalog, checked automatically.",
            "Найнижчі ціни з Hotline.ua та E-Katalog, перевіряються автоматично."))
        ttk.Button(actions, text=f"{icon('refresh')}  " + self.t("Check all now", "Перевірити все"), style="Accent.TButton", command=app.request_check).pack(side="right")
        ttk.Button(actions, text=self.t("Stop check", "Зупинити перевірку"), command=app.request_stop_check).pack(side="right", padx=(0, 8))

        # Error banner (shown only while the last cycle had an error).
        self.error_banner = tk.Frame(page, bg=WARN_SOFT, padx=14, pady=10)
        self.error_text_var = tk.StringVar(value="")
        label(self.error_banner, textvariable=self.error_text_var, bg=WARN_SOFT, fg=WARN_DOT, size=10, wrap=640).pack(side="left", fill="x", expand=True)
        ttk.Button(self.error_banner, text=self.t("Open log", "Відкрити журнал"), command=lambda: self.show_activity("log")).pack(side="right")
        app.last_error_var.trace_add("write", lambda *_: self._update_error_banner())
        app.last_error_time_var.trace_add("write", lambda *_: self._update_error_banner())

        # Summary tiles.
        tiles = tk.Frame(page, bg=BG)
        tiles.pack(fill="x", pady=(18, 0))
        self.tile_vars: dict[str, tuple[tk.StringVar, tk.StringVar]] = {}
        specs = (
            ("products", self.t("Products tracked", "Товарів під наглядом"), None, None),
            ("alerts", self.t("Alerts sent today", "Сповіщень сьогодні"), None, None),
            ("next", self.t("Next check in", "Наступна перевірка через"), app.next_var, app.status_var),
            ("telegram", self.t("Telegram alerts", "Сповіщення Telegram"), None, None),
        )
        for col, (key, title, value_var, sub_var) in enumerate(specs):
            tiles.columnconfigure(col, weight=1, uniform="tiles")
            box = card(tiles)
            box.grid(row=0, column=col, sticky="nsew", padx=(0 if col == 0 else 7, 0 if col == len(specs) - 1 else 7))
            inner = tk.Frame(box, bg=SURFACE, padx=16, pady=12)
            inner.pack(fill="both", expand=True)
            label(inner, title, fg=MUTED, size=9).pack(anchor="w")
            v = value_var or tk.StringVar(value="—")
            sv = sub_var or tk.StringVar(value="")
            label(inner, textvariable=v, size=17, weight="bold", font=DISPLAY).pack(anchor="w", pady=(2, 0))
            label(inner, textvariable=sv, fg=MUTED, size=9, wrap=190).pack(anchor="w")
            self.tile_vars[key] = (v, sv)

        # Add product.
        add = card(page)
        add.pack(fill="x", pady=(14, 0))
        add_in = tk.Frame(add, bg=SURFACE, padx=18, pady=12)
        add_in.pack(fill="x")
        add_in.columnconfigure(1, weight=1)
        label(add_in, self.t("Track a new product", "Додати товар"), size=10, weight="bold").grid(row=0, column=0, sticky="w", padx=(0, 12))
        app.new_target_url_var = tk.StringVar(value="")
        entry = ttk.Entry(add_in, textvariable=app.new_target_url_var)
        entry.grid(row=0, column=1, sticky="ew")
        app._bind_entry_edit_actions(entry)
        entry.bind("<Return>", lambda _e: app.ui_add_target(), add="+")
        app.product_url_entry = entry
        ttk.Button(add_in, text=f"{icon('add')}  " + self.t("Add product", "Додати"), style="Soft.TButton", command=app.ui_add_target).grid(row=0, column=2, sticky="e", padx=(10, 0))
        hint = tk.Frame(add_in, bg=SURFACE)
        hint.grid(row=1, column=0, columnspan=3, sticky="ew", pady=(6, 0))
        label(hint, self.t("Paste a product link from Hotline.ua or E-Katalog and press Enter.", "Встав посилання на товар з Hotline.ua або E-Katalog і натисни Enter."),
              fg=MUTED, size=9).pack(side="left")
        ttk.Button(hint, text=self.t("Export CSV", "Експорт CSV"), style="Link.TButton", command=app.ui_export_products_csv).pack(side="right")
        ttk.Button(hint, text=self.t("Import CSV", "Імпорт CSV"), style="Link.TButton", command=app.ui_import_products_csv).pack(side="right", padx=(0, 6))

        # Product list.
        lst = card(page)
        lst.pack(fill="both", expand=True, pady=(14, 0))
        bar = tk.Frame(lst, bg=SURFACE, padx=14, pady=10)
        bar.pack(fill="x")
        app.filter_changed_var = tk.BooleanVar(value=False)
        app.filter_errors_var = tk.BooleanVar(value=False)
        self.filter_seg = Segmented(bar, [("all", self.t("All", "Усі")), ("changed", self.t("Changed in 24h", "Зміни за 24 год")),
                                          ("errors", self.t("Needs attention", "Потребують уваги"))], self._on_filter, outer_bg=SURFACE)
        self.filter_seg.pack(side="left")
        all_folders = self.t("All folders", "Усі папки")
        app.all_folders_label = all_folders
        app.product_folder_var = tk.StringVar(value=all_folders)
        app.product_folder_combo = ttk.Combobox(bar, textvariable=app.product_folder_var, state="readonly", width=16, values=[all_folders])
        app.product_folder_combo.pack(side="right")
        app.product_search_var = tk.StringVar(value="")
        search_box = tk.Frame(bar, bg=SURFACE, highlightthickness=1, highlightbackground=CONTROL_BORDER, highlightcolor=ACCENT)
        search_box.pack(side="right", padx=(0, 10))
        tk.Label(search_box, text=icon("search"), bg=SURFACE, fg=MUTED, font=icon_font(10)).pack(side="left", padx=(8, 2))
        search = tk.Entry(search_box, textvariable=app.product_search_var, bd=0, relief="flat", bg=SURFACE, fg=TEXT,
                          insertbackground=TEXT, font=(FONT, 10), width=22)
        search.pack(side="left", ipady=5, padx=(2, 8))
        app._bind_entry_edit_actions(search)
        app.product_search_var.trace_add("write", lambda *_: self._debounce("search", 250, app.refresh_targets_tree))
        app.product_folder_var.trace_add("write", lambda *_: app.refresh_targets_tree())
        tk.Frame(lst, bg=DIVIDER, height=1).pack(fill="x")

        tf = tk.Frame(lst, bg=SURFACE)
        tf.pack(fill="both", expand=True)
        tf.columnconfigure(0, weight=1)
        tf.rowconfigure(0, weight=1)
        cols = ("name", "best", "where", "change", "status", "checked", "every")
        tree = ttk.Treeview(tf, columns=cols, show="headings", style="Products.Treeview", selectmode="browse")
        heads = {"name": self.t("Product", "Товар"), "best": self.t("Lowest price", "Мін. ціна"), "where": self.t("Best offer", "Де дешевше"),
                 "change": self.t("24h change", "За 24 год"), "status": self.t("Status", "Стан"), "checked": self.t("Last check", "Перевірено"),
                 "every": self.t("Checks", "Частота")}
        widths = {"name": 205, "best": 100, "where": 150, "change": 135, "status": 140, "checked": 105, "every": 95}
        for c in cols:
            tree.heading(c, text=heads[c], anchor="w")
            tree.column(c, width=widths[c], minwidth=70, stretch=c == "name", anchor="w")
        tree.tag_configure("paused", foreground="#8A909C")
        tree.tag_configure("error", background=WARN_SOFT, foreground=WARN_DOT)
        tree.tag_configure("pending", background="#FFFBF2")
        tree.tag_configure("drop", foreground=TEXT)
        ysb = ttk.Scrollbar(tf, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=ysb.set)
        tree.grid(row=0, column=0, sticky="nsew")
        ysb.grid(row=0, column=1, sticky="ns")
        tree.bind("<Button-3>", app.show_target_actions_menu)
        tree.bind("<Double-1>", lambda e: self.open_details_from_tree(e))
        tree.bind("<Return>", lambda _e: self.open_details_from_tree())
        tree.bind("<<TreeviewSelect>>", lambda _e: self._update_selection_bar())
        app.targets_tree = tree
        self.empty_label = label(tf, self.t("No products yet — paste a Hotline.ua or E-Katalog link above to start tracking.",
                                            "Товарів поки немає — встав посилання з Hotline.ua або E-Katalog вище, щоб почати."),
                                 fg=MUTED, size=10, justify="center")

        tk.Frame(lst, bg=DIVIDER, height=1).pack(fill="x")
        sel = tk.Frame(lst, bg=SURFACE, padx=14, pady=10)
        sel.pack(fill="x")
        self.sel_hint = label(sel, self.t("Select a product to see actions. Double-click opens details.", "Вибери товар, щоб побачити дії. Подвійне клацання відкриває деталі."), fg=MUTED, size=9)
        self.sel_actions = tk.Frame(sel, bg=SURFACE)
        ttk.Button(self.sel_actions, text=self.t("Details", "Деталі"), style="Soft.TButton", command=self.open_details_from_tree).pack(side="left")
        ttk.Button(self.sel_actions, text=self.t("Check now", "Перевірити"), command=app.ui_check_selected_product).pack(side="left", padx=(6, 0))
        ttk.Button(self.sel_actions, text=self.t("Edit…", "Редагувати…"), command=app.ui_edit_product).pack(side="left", padx=(6, 0))
        ttk.Button(self.sel_actions, text=self.t("Sources…", "Джерела…"), command=app.ui_manage_sources).pack(side="left", padx=(6, 0))
        self.btn_pause = ttk.Button(self.sel_actions, text="", command=app.ui_toggle_target)
        self.btn_pause.pack(side="left", padx=(6, 0))
        self.btn_notify = ttk.Button(self.sel_actions, text="", command=app.ui_toggle_target_notify)
        self.btn_notify.pack(side="left", padx=(6, 0))
        ttk.Button(self.sel_actions, text=self.t("Remove", "Видалити"), style="Danger.TButton", command=app.ui_remove_target).pack(side="right")
        self._update_selection_bar()
        page.after_idle(self._update_error_banner)
        return page

    def _on_filter(self, key: str) -> None:
        self.app.filter_changed_var.set(key == "changed")
        self.app.filter_errors_var.set(key == "errors")
        self.app.refresh_targets_tree()

    def _update_error_banner(self) -> None:
        err = str(self.app.last_error_var.get() if self.app.last_error_var is not None else "—").strip()
        when = str(self.app.last_error_time_var.get() if self.app.last_error_time_var is not None else "")
        if err and err != "—":
            self.error_text_var.set(self.t(f"The last check had a problem ({self.when(when)}): {err}", f"Під час останньої перевірки сталася помилка ({self.when(when)}): {err}"))
            self.error_banner.pack(fill="x", pady=(16, 0), after=self.error_banner.master.winfo_children()[0])
        else:
            self.error_banner.pack_forget()

    def _update_selection_bar(self) -> None:
        tree_sel = self.app.targets_tree.selection() if self.app.targets_tree is not None else ()
        if not tree_sel:
            self.sel_actions.pack_forget()
            self.sel_hint.pack(side="left")
            return
        p = self._product(str(tree_sel[0]))
        if p is None:
            return
        self.sel_hint.pack_forget()
        self.sel_actions.pack(fill="x")
        self.btn_pause.configure(text=self.t("Resume", "Відновити") if not p.get("enabled", True) else self.t("Pause", "Призупинити"))
        self.btn_notify.configure(text=self.t("Alerts on", "Увімкнути сповіщення") if not p.get("notify", True) else self.t("Alerts off", "Вимкнути сповіщення"))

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
        h = info["health"]
        if h == "paused":
            return "‖  " + self.t("Paused", "Призупинено")
        if h == "error":
            return "●  " + self.t(f"Problem: {', '.join(info['errors'])}", f"Проблема: {', '.join(info['errors'])}")
        if h == "pending":
            return "●  " + self.t("Confirming a change", "Підтвердження зміни")
        if h == "ok":
            return "●  " + self.t("Up to date", "Актуально")
        if h == "nosource":
            return "○  " + self.t("No active sources", "Немає активних джерел")
        return "○  " + self.t("Waiting for first check", "Очікує першої перевірки")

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
        selected = tree.selection()
        for iid in tree.get_children():
            tree.delete(iid)
        search = str(app.product_search_var.get()).strip().lower()
        all_folders = app.all_folders_label
        folder_filter = str(app.product_folder_var.get() or all_folders)
        only_changed = bool(app.filter_changed_var.get())
        errors_only = bool(app.filter_errors_var.get())
        state = m.load_state()
        defaults_min = float(app.current_settings().get("interval_minutes", 15) or 15)
        shown = 0
        for raw in app.products_data:
            p = m.normalize_product(raw)
            info = self.product_info(p, state)
            src_names = " ".join(m.source_label(str(t.get("source", ""))) for t in info["targets"])
            hay = " ".join([p["name"], p.get("folder", ""), " ".join(p.get("tags", [])), src_names]).lower()
            if search and search not in hay:
                continue
            if folder_filter and folder_filter != all_folders and p.get("folder", "") != folder_filter:
                continue
            if only_changed:
                lc = info["last_change"]
                if lc is None or (datetime.now().astimezone() - lc).total_seconds() > 86400:
                    continue
            if errors_only and info["health"] != "error":
                continue
            name = p["name"]
            if p.get("folder"):
                name += f"   ·  {p['folder']}"
            if not p.get("notify", True):
                name += self.t("   ·  alerts off", "   ·  без сповіщень")
            best = info["best"]
            where = f"{best.shop} · {m.source_label(best.source)}" if best else "—"
            interval = p.get("interval_minutes")
            minutes = float(interval) if interval not in (None, "", 0) else defaults_min
            every = self.t(f"Every {minutes:g} min", f"Кожні {minutes:g} хв")
            tags = []
            if info["health"] in ("paused", "error", "pending"):
                tags.append(info["health"])
            tree.insert("", "end", iid=p["id"], tags=tags, values=(
                name, self.price(info["current"]), where, self.change_text(info["change"]), self.status_text(info),
                self.when(info["last_check"].strftime("%Y-%m-%d %H:%M:%S %z")) if info["last_check"] else "—", every))
            shown += 1
        folders = sorted({str(p.get("folder") or "") for p in app.products_data if str(p.get("folder") or "").strip()})
        app.product_folder_combo.configure(values=[all_folders, *folders])
        for iid in selected:
            if tree.exists(iid):
                tree.selection_set(iid)
                tree.see(iid)
        if shown == 0:
            msg = self.t("No products yet — paste a Hotline.ua or E-Katalog link above to start tracking.",
                         "Товарів поки немає — встав посилання з Hotline.ua або E-Katalog вище, щоб почати.") if not app.products_data else \
                self.t("No products match the current filter.", "Жоден товар не відповідає фільтру.")
            self.empty_label.configure(text=msg)
            self.empty_label.place(relx=0.5, rely=0.55, anchor="center")
        else:
            self.empty_label.place_forget()
        self.refresh_dashboard()
        self._update_selection_bar()
        if self.page == "details":
            self.refresh_details()
        if self.page == "activity":
            self.refresh_activity()

    def refresh_dashboard(self) -> None:
        app = self.app
        enabled = [p for p in app.products_data if p.get("enabled", True)]
        links = [t for t in app.targets_data if t.get("enabled", True)]
        self.nav_count_var.set(str(len(app.products_data)))
        v, sv = self.tile_vars["products"]
        v.set(str(len(enabled)))
        paused = len(app.products_data) - len(enabled)
        sub = self.t(f"{len(links)} shop links", f"посилань: {len(links)}")
        if paused:
            sub += self.t(f" · {paused} paused", f" · призупинено: {paused}")
        sv.set(sub)
        v, sv = self.tile_vars["alerts"]
        today = datetime.now().astimezone().date()
        sent = []
        for row in self._notifications(600):
            dt = parse_ts(row.get("timestamp"))
            if dt and dt.date() == today and str(row.get("status", "")).startswith("sent"):
                sent.append(dt)
        v.set(str(len(sent)))
        sv.set(self.t(f"Last at {max(sent):%H:%M}", f"Останнє о {max(sent):%H:%M}") if sent else self.t("None yet today", "Сьогодні ще не було"))
        st = app.current_settings()
        v, sv = self.tile_vars["telegram"]
        on = bool(st.get("telegram_enabled", False))
        v.set(self.t("On", "Увімк.") if on else self.t("Off", "Вимк."))
        if not on:
            sv.set(self.t("Turn on in Settings", "Увімкни в налаштуваннях"))
        elif st.get("quiet_hours_enabled"):
            sv.set(self.t(f"Quiet {st.get('quiet_hours_start', '23:00')}–{st.get('quiet_hours_end', '08:00')}", f"Тиша {st.get('quiet_hours_start', '23:00')}–{st.get('quiet_hours_end', '08:00')}"))
        else:
            sv.set(self.t("No quiet hours", "Без тихих годин"))
        self._update_status_card()

    def open_details_from_tree(self, event=None) -> None:
        tree = self.app.targets_tree
        if event is not None and tree is not None:
            row = tree.identify_row(event.y)
            if not row:
                return
            tree.selection_set(row)
        sel = tree.selection() if tree is not None else ()
        if sel:
            self.show_details(str(sel[0]))

    # ================================================================ DETAILS
    def _build_details(self, parent: tk.Misc) -> tk.Frame:
        app = self.app
        outer = tk.Frame(parent, bg=BG)
        sf = ScrollFrame(outer)
        sf.pack(fill="both", expand=True)
        page = tk.Frame(sf.inner, bg=BG, padx=28, pady=18)
        page.pack(fill="both", expand=True)
        self.details_scroll = sf

        ttk.Button(page, text=f"{icon('back')}  " + self.t("All products", "Усі товари"), style="PageLink.TButton",
                   command=lambda: self.show_page("products")).pack(anchor="w")
        head = tk.Frame(page, bg=BG)
        head.pack(fill="x", pady=(8, 0))
        left = tk.Frame(head, bg=BG)
        left.pack(side="left", fill="x", expand=True)
        self.d_title = tk.StringVar(value="")
        label(left, textvariable=self.d_title, bg=BG, size=20, weight="bold", font=DISPLAY).pack(anchor="w")
        self.d_chips = tk.Frame(left, bg=BG)
        self.d_chips.pack(anchor="w", pady=(6, 0))
        acts = tk.Frame(head, bg=BG)
        acts.pack(side="right", anchor="n")
        ttk.Button(acts, text=f"{icon('refresh')}  " + self.t("Check now", "Перевірити"), style="Accent.TButton", command=app.ui_check_selected_product).pack(side="right")
        ttk.Button(acts, text=self.t("Price history…", "Історія цін…"), command=app.ui_open_history).pack(side="right", padx=(0, 8))
        ttk.Button(acts, text=self.t("Edit product…", "Редагувати…"), command=app.ui_edit_product).pack(side="right", padx=(0, 8))

        # Summary strip.
        summary = card(page)
        summary.pack(fill="x", pady=(16, 0))
        strip = tk.Frame(summary, bg=SURFACE, padx=20, pady=16)
        strip.pack(fill="x")
        self.d_vars: dict[str, tk.StringVar] = {k: tk.StringVar(value="") for k in
                                                ("best", "best_where", "change", "change_sub", "low", "low_sub", "target", "target_sub")}
        cols = (
            (self.t("Lowest price right now", "Найнижча ціна зараз"), "best", "best_where", 22),
            (self.t("Change in 24 hours", "Зміна за 24 години"), "change", "change_sub", 15),
            (self.t("Lowest ever seen", "Найнижча за весь час"), "low", "low_sub", 15),
            (self.t("Your target price", "Твоя цільова ціна"), "target", "target_sub", 15),
        )
        for i, (title, vk, sk, size) in enumerate(cols):
            strip.columnconfigure(i, weight=2 if i == 0 else 1, uniform="sum")
            cell = tk.Frame(strip, bg=SURFACE)
            cell.grid(row=0, column=i, sticky="nsew", padx=(0 if i == 0 else 18, 0))
            if i:
                tk.Frame(cell, bg=DIVIDER, width=1).pack(side="left", fill="y", padx=(0, 18))
            box = tk.Frame(cell, bg=SURFACE)
            box.pack(side="left", fill="both", expand=True)
            label(box, title, fg=MUTED, size=9).pack(anchor="w")
            lbl = label(box, textvariable=self.d_vars[vk], size=size, weight="bold", font=DISPLAY)
            lbl.pack(anchor="w", pady=(2, 0))
            if vk == "change":
                self.d_change_label = lbl
            label(box, textvariable=self.d_vars[sk], fg=MUTED, size=9, wrap=260 if i == 0 else 125).pack(anchor="w")
        self.d_target_btn = ttk.Button(strip, text=self.t("Set a target price…", "Задати цільову ціну…"), style="Link.TButton", command=app.ui_edit_product)

        body = tk.Frame(page, bg=BG)
        body.pack(fill="both", expand=True, pady=(14, 0))
        body.columnconfigure(0, weight=3, uniform="body")
        body.columnconfigure(1, weight=2, uniform="body")
        left_col = tk.Frame(body, bg=BG)
        left_col.grid(row=0, column=0, sticky="nsew", padx=(0, 7))
        right_col = tk.Frame(body, bg=BG)
        right_col.grid(row=0, column=1, sticky="nsew", padx=(7, 0))

        chart_card = card(left_col)
        chart_card.pack(fill="x")
        row = self._card_title(chart_card, self.t("Price history · lowest offer", "Історія цін · найнижча пропозиція"))
        self.d_period = Segmented(row, [("7", self.t("7 days", "7 днів")), ("30", self.t("30 days", "30 днів")), ("0", self.t("All", "Усе"))],
                                  self._on_period, bg="#F1F2F4", outer_bg=SURFACE, value="30")
        self.d_period.pack(side="right")
        self.d_legend = tk.Frame(chart_card, bg=SURFACE)
        self.d_legend.pack(fill="x", padx=18)
        self.d_note = tk.StringVar(value="")
        label(chart_card, textvariable=self.d_note, fg=MUTED, size=9).pack(anchor="w", padx=18)
        self.d_chart = tk.Canvas(chart_card, bg=SURFACE, height=250, highlightthickness=0)
        self.d_chart.pack(fill="x", padx=12, pady=(4, 12))
        self.d_chart.bind("<Configure>", lambda _e: self._debounce("chart", 60, self._draw_chart))
        self.d_chart.bind("<Motion>", self._chart_hover)
        self.d_chart.bind("<Leave>", lambda _e: self._chart_hover(None))

        offers_card = card(left_col)
        offers_card.pack(fill="x", pady=(14, 0))
        self.d_offers_title = tk.StringVar(value="")
        row = self._card_title(offers_card, self.t("Cheapest offers right now", "Найдешевші пропозиції зараз"))
        label(row, textvariable=self.d_offers_title, fg=MUTED, size=9).pack(side="right")
        of = tk.Frame(offers_card, bg=SURFACE)
        of.pack(fill="x")
        ocols = ("rank", "shop", "source", "price", "diff")
        self.d_offers = ttk.Treeview(of, columns=ocols, show="headings", height=8, selectmode="browse")
        for c, txt, w, anchor in (("rank", "#", 40, "center"), ("shop", self.t("Shop", "Магазин"), 200, "w"), ("source", self.t("Listed on", "Джерело"), 110, "w"),
                                  ("price", self.t("Price", "Ціна"), 110, "e"), ("diff", self.t("vs lowest", "від найнижчої"), 110, "e")):
            self.d_offers.heading(c, text=txt, anchor=anchor)
            self.d_offers.column(c, width=w, minwidth=36, stretch=c == "shop", anchor=anchor)
        self.d_offers.tag_configure("best", background="#F1F9F3", font=(FONT, 10, "bold"))
        osb = ttk.Scrollbar(of, orient="vertical", command=self.d_offers.yview)
        self.d_offers.configure(yscrollcommand=osb.set)
        self.d_offers.pack(side="left", fill="x", expand=True)
        osb.pack(side="right", fill="y")
        self.d_offer_urls: dict[str, str] = {}
        self.d_offers.bind("<Double-1>", self._open_offer)
        label(offers_card, self.t("Double-click an offer to open it in your browser.", "Двічі клацни пропозицію, щоб відкрити її в браузері."), fg=MUTED, size=9).pack(anchor="w", padx=18, pady=(6, 12))

        src_card = card(right_col)
        src_card.pack(fill="x")
        row = self._card_title(src_card, self.t("Where we look", "Де шукаємо"))
        ttk.Button(row, text=self.t("Manage…", "Керувати…"), style="Link.TButton", command=app.ui_manage_sources).pack(side="right")
        self.d_sources = tk.Frame(src_card, bg=SURFACE)
        self.d_sources.pack(fill="x", padx=18, pady=(0, 14))

        alerts_card = card(right_col)
        alerts_card.pack(fill="x", pady=(14, 0))
        row = self._card_title(alerts_card, self.t("When to notify me", "Коли сповіщати"))
        ttk.Button(row, text=self.t("Edit…", "Змінити…"), style="Link.TButton", command=app.ui_edit_product).pack(side="right")
        self.d_rules = tk.Frame(alerts_card, bg=SURFACE)
        self.d_rules.pack(fill="x", padx=18, pady=(0, 14))
        return outer

    def show_details(self, pid: str) -> None:
        self.detail_pid = str(pid)
        tree = self.app.targets_tree
        if tree is not None and tree.exists(self.detail_pid):
            tree.selection_set(self.detail_pid)
        self.show_page("details")
        try:
            self.details_scroll.canvas.yview_moveto(0)
        except Exception:
            pass

    def _on_period(self, key: str) -> None:
        self.chart_days = int(key)
        self._draw_chart()

    def _open_offer(self, _event=None) -> None:
        sel = self.d_offers.selection()
        if sel and self.d_offer_urls.get(sel[0]):
            webbrowser.open(self.d_offer_urls[sel[0]])

    def refresh_details(self) -> None:
        app, m = self.app, self.m
        raw = self._product(self.detail_pid)
        if raw is None:
            if self.page == "details":
                self.detail_pid = None
                self.page = "products"
                self.pages["products"].tkraise()
                for key, item in self.nav_items.items():
                    item["set_active"](key == "products")
            return
        p = m.normalize_product(raw)
        st = app.current_settings()
        info = self.product_info(p, m.load_state())
        self._detail_info = info
        self.d_title.set(p["name"])
        for w in self.d_chips.winfo_children():
            w.destroy()
        chips = []
        if p.get("folder"):
            chips.append((self.t(f"Folder: {p['folder']}", f"Папка: {p['folder']}"), "#E7E9ED", TEXT_2))
        if not p.get("enabled", True):
            chips.append((self.t("Paused", "Призупинено"), "#E7E9ED", MUTED))
        chips.append((self.t("Alerts on", "Сповіщення увімкнено"), GOOD_SOFT, GOOD) if p.get("notify", True) else (self.t("Alerts off", "Сповіщення вимкнено"), "#E7E9ED", MUTED))
        interval = p.get("interval_minutes")
        minutes = float(interval) if interval not in (None, "", 0) else float(st.get("interval_minutes", 15) or 15)
        chips.append((self.t(f"Checked every {minutes:g} min", f"Перевірка кожні {minutes:g} хв"), "#E7E9ED", TEXT_2))
        for text, bg, fg in chips:
            chip(self.d_chips, text, bg, fg).pack(side="left", padx=(0, 6))

        best = info["best"]
        self.d_vars["best"].set(self.price(info["current"]))
        self.d_vars["best_where"].set(self.t(f"at {best.shop} via {m.source_label(best.source)}", f"у {best.shop} на {m.source_label(best.source)}") if best else self.t("No offers yet — run a check.", "Пропозицій ще немає — запусти перевірку."))
        change = info["change"]
        since = self.t("compared with 24 hours ago", "порівняно з цінами добу тому")
        if change and change[0]:
            delta, pct = change
            pct_txt = f"{abs(pct):.1f}%".replace(".", "," if self.is_uk() else ".")
            self.d_vars["change"].set(f"{'▼' if delta < 0 else '▲'} {m.fmt_price(abs(delta))}")
            self.d_vars["change_sub"].set(f"{'−' if delta < 0 else '+'}{pct_txt} · {since}")
        else:
            self.d_vars["change"].set(self.change_text(change))
            self.d_vars["change_sub"].set(since if change else self.t("Not enough history yet", "Ще замало історії"))
        self.d_change_label.configure(fg=BAD if change and change[0] < 0 else (GOOD if change and change[0] > 0 else TEXT))
        low = info["historical_low"]
        self.d_vars["low"].set(self.price(low))
        if low and info["current"] and info["current"] <= low:
            self.d_vars["low_sub"].set(self.t("Today is the lowest point", "Зараз найнижча ціна"))
        elif low and info["current"]:
            self.d_vars["low_sub"].set(self.t(f"{self.m.fmt_price(info['current'] - low)} above it now", f"Зараз на {self.m.fmt_price(info['current'] - low)} вище"))
        else:
            self.d_vars["low_sub"].set("")
        target = p.get("target_price")
        if target:
            self.d_vars["target"].set(self.price(int(target)))
            if info["current"] and info["current"] <= int(target):
                self.d_vars["target_sub"].set(self.t("Reached — the price is at or below it", "Досягнуто — ціна не вища"))
            elif info["current"]:
                self.d_vars["target_sub"].set(self.t(f"{self.m.fmt_price(info['current'] - int(target))} to go", f"Ще {self.m.fmt_price(info['current'] - int(target))}"))
            else:
                self.d_vars["target_sub"].set("")
            self.d_target_btn.grid_forget()
        else:
            self.d_vars["target"].set(self.t("Not set", "Не задано"))
            self.d_vars["target_sub"].set("")
            self.d_target_btn.grid(row=1, column=2, columnspan=2, sticky="e")

        # Offers.
        for iid in self.d_offers.get_children():
            self.d_offers.delete(iid)
        self.d_offer_urls.clear()
        combined = info["combined"]
        lowest = combined[0].price if combined else 0
        for i, o in enumerate(combined, 1):
            iid = f"o{i}"
            self.d_offer_urls[iid] = o.url
            diff = "—" if o.price == lowest else "+" + m.fmt_price(o.price - lowest)
            self.d_offers.insert("", "end", iid=iid, tags=("best",) if i == 1 else (), values=(i, o.shop, m.source_label(o.source), m.fmt_price(o.price), diff))
        self.d_offers.configure(height=max(3, min(len(combined), 10)))
        self.d_offers_title.set(self.t(f"{len(combined)} shops · all sources", f"магазинів: {len(combined)} · усі джерела") if combined else "")

        # Sources.
        for w in self.d_sources.winfo_children():
            w.destroy()
        if not info["sources"]:
            label(self.d_sources, self.t("No sources yet.", "Джерел ще немає."), fg=MUTED).pack(anchor="w")
        for src in info["sources"]:
            t = src["target"]
            source = str(t.get("source", ""))
            box = tk.Frame(self.d_sources, bg=SURFACE, highlightthickness=1, highlightbackground=DIVIDER, padx=12, pady=10)
            box.pack(fill="x", pady=(0, 8))
            soft, fg = SOURCE_CHIPS.get(source, ("#F1F2F4", TEXT_2))
            badge = tk.Label(box, text=(m.source_label(source)[:1] or "?"), bg=soft, fg=fg, font=(FONT, 11, "bold"), width=3, pady=4)
            badge.pack(side="left", anchor="n")
            txt = tk.Frame(box, bg=SURFACE)
            txt.pack(side="left", fill="x", expand=True, padx=(12, 0))
            label(txt, m.source_label(source), size=10, weight="bold").pack(anchor="w")
            offers = src["offers"]
            if offers:
                label(txt, self.t(f"{len(offers)} offers · lowest {m.fmt_price(min(o.price for o in offers))}", f"пропозицій: {len(offers)} · від {m.fmt_price(min(o.price for o in offers))}"), fg=MUTED, size=9).pack(anchor="w")
            if not t.get("enabled", True):
                label(txt, self.t("Turned off", "Вимкнено"), fg=MUTED, size=9).pack(anchor="w")
            elif src["error"]:
                label(txt, "●  " + self.t("Problem: ", "Проблема: ") + m.compact_error_string(src["error"], 140), fg=WARN_DOT, size=9, wrap=240).pack(anchor="w")
            elif src["ok_at"]:
                label(txt, "●  " + self.t(f"Working · checked {self.when(src['ok_at'].strftime('%Y-%m-%d %H:%M:%S %z'))}", f"Працює · перевірено {self.when(src['ok_at'].strftime('%Y-%m-%d %H:%M:%S %z'))}"), fg=GOOD, size=9).pack(anchor="w")
            else:
                label(txt, "○  " + self.t("Not checked yet", "Ще не перевірялось"), fg=MUTED, size=9).pack(anchor="w")
            url = str(t.get("url", ""))
            link = label(box, icon("open"), fg=MUTED, size=11, font=ICON_FONT or FONT, cursor="hand2")
            link.pack(side="right", anchor="n")
            link.bind("<Button-1>", lambda _e, u=url: webbrowser.open(u) if u else None)

        # Notification rules.
        for w in self.d_rules.winfo_children():
            w.destroy()
        rules = []
        if not p.get("notify", True):
            rules.append((False, self.t("Alerts are turned off for this product.", "Сповіщення для цього товару вимкнено.")))
        else:
            if st.get("notify_on_price_change", True):
                rules.append((True, self.t(f"Any price changes by {st.get('notify_min_change_abs', 100)} грн or {st.get('notify_min_change_percent', 0.3)}% or more",
                                           f"Будь-яка ціна змінюється на {st.get('notify_min_change_abs', 100)} грн або {st.get('notify_min_change_percent', 0.3)}% і більше")))
            if p.get("target_price"):
                rules.append((True, self.t(f"The price drops to {m.fmt_price(int(p['target_price']))} or lower", f"Ціна падає до {m.fmt_price(int(p['target_price']))} або нижче")))
            if float(p.get("notify_drop_abs") or 0) > 0:
                rules.append((True, self.t(f"The lowest price drops by {m.fmt_price(int(float(p['notify_drop_abs'])))} or more", f"Найнижча ціна падає на {m.fmt_price(int(float(p['notify_drop_abs'])))} і більше")))
            if float(p.get("notify_drop_percent") or 0) > 0:
                rules.append((True, self.t(f"The lowest price drops by {float(p['notify_drop_percent']):g}% or more", f"Найнижча ціна падає на {float(p['notify_drop_percent']):g}% і більше")))
            if p.get("notify_new_low", True):
                rules.append((True, self.t("A new all-time low appears", "З’являється новий історичний мінімум")))
            if st.get("notify_on_top_change", False):
                rules.append((True, self.t("Shops swap places in the top list", "Магазини міняються місцями в TOP")))
        if float(p.get("anomaly_percent") or 0) > 0 and p.get("verify_suspicious", True):
            rules.append((None, self.t(f"Jumps over {float(p['anomaly_percent']):g}% are re-checked before alerting", f"Стрибки понад {float(p['anomaly_percent']):g}% перевіряються повторно")))
        for kind, text in rules:
            row = tk.Frame(self.d_rules, bg=SURFACE)
            row.pack(fill="x", pady=3)
            mark, colour = (icon("check"), GOOD) if kind else ((icon("warning"), MUTED) if kind is False else (icon("check"), MUTED))
            tk.Label(row, text=mark, bg=SURFACE, fg=colour, font=icon_font(10)).pack(side="left", anchor="n", pady=(2, 0))
            label(row, text, size=10, wrap=280).pack(side="left", padx=(8, 0), fill="x")
        self._draw_chart()

    def _draw_chart(self) -> None:
        canvas = getattr(self, "d_chart", None)
        info = getattr(self, "_detail_info", None)
        if canvas is None or info is None:
            return
        m = self.m
        canvas.delete("all")
        self._chart_geo = None
        for w in self.d_legend.winfo_children():
            w.destroy()
        w = max(canvas.winfo_width(), px(420))
        h = max(canvas.winfo_height(), px(220))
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
            self.d_note.set(note)
            return
        lo = min(p[1] for p in points)
        hi = max(p[1] for p in points)
        ticks = nice_ticks(lo, hi, 4)
        plo, phi = ticks[0], ticks[-1]
        t0 = min(p[0] for p in points)
        t1 = max(p[0] for p in points)
        try:
            label_w = max(tkfont.Font(family=FONT, size=9).measure(m.fmt_price(int(v))) for v in (plo, phi))
        except Exception:
            label_w = 70
        x0, x1, y0, y1 = label_w + px(18), w - px(22), px(12), h - px(30)

        def xy(ts: float, price: float) -> tuple[float, float]:
            x = x0 + (ts - t0) / max(t1 - t0, 1) * (x1 - x0) if t1 > t0 else (x0 + x1) / 2
            y = y1 - (price - plo) / max(phi - plo, 1) * (y1 - y0)
            return x, y

        tick_ys = [y1 - (v - plo) / max(phi - plo, 1) * (y1 - y0) for v in ticks]
        ordered = sorted(daily.items(), key=lambda kv: 0 if kv[0] == "hotline" else 1, reverse=True)  # Hotline on top
        px_series = [(src, [xy(ts, p) for ts, p in pts]) for src, pts in ordered]
        photo = render_chart_image(w, h, (x0, y0, x1, y1), tick_ys,
                                   [(SOURCE_COLORS.get(src, "#9333EA"), pts) for src, pts in px_series]) if Image is not None else None
        if photo is not None:
            self._chart_photo = photo  # keep a reference so Tk does not drop the image
            canvas.create_image(0, 0, image=photo, anchor="nw")
        else:
            for y in tick_ys:
                canvas.create_line(x0, y, x1, y, fill=DIVIDER)
            for src, pts in px_series:
                if len(pts) >= 2:
                    canvas.create_line(*[c for p in monotone_curve(pts) for c in p], fill=SOURCE_COLORS.get(src, "#9333EA"), width=2.5, capstyle="round", joinstyle="round")
        for v, y in zip(ticks, tick_ys, strict=True):
            canvas.create_text(x0 - px(10), y, text=m.fmt_price(int(v)), anchor="e", fill=MUTED, font=(FONT, 9))

        days = sorted({datetime.fromtimestamp(p[0]).date() for p in points})
        months = UK_MONTHS if self.is_uk() else EN_MONTHS
        last_x = -1e9
        for d in days:
            ts = datetime(d.year, d.month, d.day, 12).timestamp()
            x, _ = xy(min(max(ts, t0), t1), lo)
            if x - last_x < px(56):
                continue
            last_x = x
            canvas.create_text(x, y1 + px(16), text=f"{d.day} {months[d.month - 1]}", fill=MUTED, font=(FONT, 9))
        for src, pts in ordered[::-1]:
            colour = SOURCE_COLORS.get(src, "#9333EA")
            item = tk.Frame(self.d_legend, bg=SURFACE)
            item.pack(side="left", padx=(0, 16))
            tk.Frame(item, bg=colour, width=14, height=3).pack(side="left", pady=(2, 0))
            label(item, f"{m.source_label(src)} · {m.fmt_price(pts[-1][1])}", fg=TEXT_2, size=9).pack(side="left", padx=(6, 0))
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
        self.d_note.set(note)

    def _chart_hover(self, event=None) -> None:
        canvas, geo = self.d_chart, getattr(self, "_chart_geo", None)
        canvas.delete("hover")
        if event is None or not geo or not geo["days"] or not (geo["x0"] - px(12) <= event.x <= geo["x1"] + px(12)):
            return
        xs = [d[0] for d in geo["days"]]
        i = min(range(len(xs)), key=lambda k: abs(xs[k] - event.x))
        x, key, prices = geo["days"][i]
        canvas.create_line(x, geo["y0"], x, geo["y1"], fill="#C3C8D0", dash=(3, 3), tags="hover")
        lines = []
        for src in sorted(prices, key=lambda s: 0 if s == "hotline" else 1):
            price, y = prices[src]
            colour = SOURCE_COLORS.get(src, "#9333EA")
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
        self.activity_seg = Segmented(actions, [("alerts", self.t("Alerts sent", "Надіслані сповіщення")), ("log", self.t("Technical log", "Технічний журнал"))],
                                      self.show_activity)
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
        tree.tag_configure("quiet", foreground="#8A909C")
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
                               padx=12, pady=10, insertbackground=LOG_FG, selectbackground="#2B4A8B", selectforeground="#FFFFFF", relief="flat")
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
                             lambda k: v["language"].set(k), bg="#F1F2F4", outer_bg=SURFACE, value=v["language"].get())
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
        label(bar, textvariable=self.update_bar_text, bg=ACCENT_SOFT, fg="#1E3A8A", size=10, weight="bold").pack(side="left")
        close = label(bar, "×", bg=ACCENT_SOFT, fg="#1E3A8A", size=14, cursor="hand2")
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
                        lambda k: v["update_check_frequency"].set(k), bg="#F1F2F4", outer_bg=SURFACE, value=v["update_check_frequency"].get())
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
