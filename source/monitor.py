from __future__ import annotations

import contextlib
import csv
import ctypes
import hashlib
import html
import io
from html.parser import HTMLParser
import json
import math
import os
import queue
import re
import shutil
import subprocess
import sys
import threading
import time
import traceback
import tempfile
import zipfile
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from dataclasses import dataclass, asdict
from datetime import datetime, time as dtime
from pathlib import Path, PurePosixPath
from typing import Optional, Any
from urllib.parse import urlsplit, urlunsplit

import pystray
from PIL import Image, ImageDraw
from playwright.sync_api import sync_playwright, TimeoutError as PlaywrightTimeoutError

try:
    import pm_ui
except Exception:
    pm_ui = None
try:
    import pm_update
except Exception:
    pm_update = None

from pm_features import (
    normalize_product, ensure_product_model, targets_for_product, parse_price,
    product_id_for_name, product_name_key, parse_seller_aliases, canonical_seller, seller_match_key,
    in_quiet_hours, parse_hhmm, append_jsonl, read_jsonl, is_newer_version, render_template_advanced,
    read_best_history,
)

try:
    import tkinter as tk
    from tkinter import ttk, messagebox, simpledialog, filedialog
    import tkinter.font as tkfont
except Exception:
    tk = None
    ttk = None
    messagebox = None
    simpledialog = None
    filedialog = None
    tkfont = None

APP_NAME = "Price Monitor"
LEGACY_APP_NAME = "Hotline EcoFlow Monitor"
DISPLAY_NAME = "Price Monitor"
APP_VERSION = "3.4.0"
IS_FROZEN = bool(getattr(sys, "frozen", False))
# Frozen (PyInstaller) builds read bundled resources from _MEIPASS and keep runtime
# data next to the EXE in ./app, so the program folder itself stays clean.
CODE_DIR = Path(getattr(sys, "_MEIPASS", Path(__file__).resolve().parent))
PROGRAM_DIR = Path(sys.executable).resolve().parent if IS_FROZEN else CODE_DIR.parent
WORK_DIR = PROGRAM_DIR / "app" if IS_FROZEN else PROGRAM_DIR
LEGACY_APP_DIR = Path(os.getenv("LOCALAPPDATA", Path.home())) / "HotlineEcoFlowMonitor"
LEGACY_PRICE_MONITOR_DIR = Path(os.getenv("LOCALAPPDATA", Path.home())) / "PriceMonitor"
# Portable runtime lives in the clean program root; implementation files live in ./app.
APP_DIR = WORK_DIR / "data"
BACKUPS_DIR = WORK_DIR / "backups"
TEMPLATE_VERSIONS_DIR = APP_DIR / "template_versions"
APP_DIR.mkdir(parents=True, exist_ok=True)
BACKUPS_DIR.mkdir(parents=True, exist_ok=True)
TEMPLATE_VERSIONS_DIR.mkdir(parents=True, exist_ok=True)
STATE_FILE = APP_DIR / "state.json"
LOG_FILE = APP_DIR / "monitor.log"
HISTORY_FILE = APP_DIR / "history_v2.csv"
NOTIFICATION_HISTORY_FILE = APP_DIR / "notifications.jsonl"
QUIET_QUEUE_FILE = APP_DIR / "quiet_queue.json"
UPDATE_DOWNLOAD_DIR = WORK_DIR / "updates"
UPDATE_DOWNLOAD_DIR.mkdir(parents=True, exist_ok=True)
BROWSER_STATE_FILE = APP_DIR / "browser-state.json"
UPDATE_STATE_FILE = APP_DIR / "update_state.json"
SETTINGS_FILE = APP_DIR / "settings.json"
SETTINGS_BACKUP_FILE = APP_DIR / "settings.json.bak"  # last good copy, used if settings.json gets damaged
BUNDLED_SETTINGS_FILE = CODE_DIR / "default_settings.json"
APP_ICON_ICO = CODE_DIR / "price_monitor.ico"
WINDOWS_APP_ID = "PriceMonitor.Desktop"


def language_code(settings: Optional[dict] = None) -> str:
    value = str((settings or {}).get("language", "en") or "en").strip().lower()
    return "uk" if value in {"uk", "ua", "ukrainian", "українська"} else "en"


def tr(settings: Optional[dict], english: str, ukrainian: str) -> str:
    """Return a system/UI string in the selected application language."""
    return ukrainian if language_code(settings) == "uk" else english


_APP_LANGUAGE = "en"


def set_app_language(settings: Optional[dict]) -> None:
    global _APP_LANGUAGE
    _APP_LANGUAGE = language_code(settings)


def tr_app(english: str, ukrainian: str) -> str:
    """Like tr(), for code that has no settings at hand (URL checks, page fetchers, Telegram)."""
    return ukrainian if _APP_LANGUAGE == "uk" else english


def startup_status(settings: Optional[dict]) -> str:
    """Return a truthful initial status before the scheduler's first cycle."""
    current = settings if isinstance(settings, dict) else {}
    enabled_products = any(isinstance(product, dict) and product.get("enabled", True) for product in current.get("products", []))
    if not enabled_products:
        return tr(current, "Idle · no enabled products", "Очікування · немає увімкнених товарів")
    if not bool(current.get("run_update_on_startup", True)):
        return tr(current, "Idle · waiting for scheduled check", "Очікування · наступна перевірка за розкладом")
    return tr(current, "Starting…", "Запуск…")


def _copy_tree_contents(source: Path, destination: Path) -> int:
    """Copy runtime files without deleting or modifying the source."""
    copied = 0
    if not source.exists() or not source.is_dir():
        return copied
    for item in source.rglob("*"):
        try:
            rel = item.relative_to(source)
            target = destination / rel
            if item.is_dir():
                target.mkdir(parents=True, exist_ok=True)
            elif item.is_file() and not target.exists():
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(item, target)
                copied += 1
        except Exception:
            pass
    return copied


def _migrate_runtime_to_portable_dir() -> None:
    """Populate app/data on the first run, without deleting older portable or AppData sources.

    Later runs must not copy anything: files the user deleted (template versions, history)
    would come back, and an unrelated "data" folder beside the EXE would be swallowed.
    """
    first_run = not SETTINGS_FILE.exists() and not SETTINGS_BACKUP_FILE.exists()
    if IS_FROZEN:
        # Older portable EXE builds kept data/backups/updates directly beside the EXE.
        if first_run and (PROGRAM_DIR / "data" / "settings.json").exists():
            _copy_tree_contents(PROGRAM_DIR / "data", APP_DIR)
            _copy_tree_contents(PROGRAM_DIR / "backups", BACKUPS_DIR)
            _copy_tree_contents(PROGRAM_DIR / "updates", UPDATE_DOWNLOAD_DIR)
        for source_name, destination_name in (("PORTABLE_README_UA.txt", "README_UA.txt"), ("products_example.csv", "products_example.csv")):
            source = CODE_DIR / source_name
            destination = WORK_DIR / destination_name
            if not source.exists():
                continue
            if destination.exists():
                continue
            try:
                shutil.copy2(source, destination)
            except Exception:
                pass
    if not first_run:
        return
    # Future portable upgrades are often unpacked into a NEW sibling version folder.
    # If this local data folder is empty, prefer the newest sibling Price Monitor
    # portable data before falling back to the old AppData runtime.
    if not SETTINGS_FILE.exists():
        candidates: list[tuple[float, Path]] = []
        try:
            for sibling in PROGRAM_DIR.parent.iterdir():
                if not sibling.is_dir() or sibling.resolve() == PROGRAM_DIR.resolve():
                    continue
                if not (sibling.name.lower().startswith("price_monitor") or sibling.name.lower().startswith("price monitor")):
                    continue
                for candidate_data in (sibling / "app" / "data", sibling / "data"):
                    candidate_settings = candidate_data / "settings.json"
                    if candidate_settings.exists():
                        candidates.append((candidate_settings.stat().st_mtime, candidate_data))
        except Exception:
            candidates = []
        if candidates:
            candidates.sort(key=lambda x: x[0], reverse=True)
            _copy_tree_contents(candidates[0][1], APP_DIR)

    # First portable release migration: prefer the current Price Monitor AppData runtime.
    # Only use the old EcoFlow runtime for files still missing after that migration.
    _copy_tree_contents(LEGACY_PRICE_MONITOR_DIR, APP_DIR)
    legacy_map = (
        ("settings.json", "settings.json"),
        ("state.json", "state.json"),
        ("browser-state.json", "browser-state.json"),
        ("history.csv", "legacy_history.csv"),
    )
    if LEGACY_APP_DIR.exists():
        for old_name, new_name in legacy_map:
            src = LEGACY_APP_DIR / old_name
            dst = APP_DIR / new_name
            if src.exists() and not dst.exists():
                try:
                    shutil.copy2(src, dst)
                except Exception:
                    pass


_migrate_runtime_to_portable_dir()

DEFAULT_HOTLINE_URL = "https://hotline.ua/ua/mobile-zaryadnye-stancii/ecoflow-delta-3-max-fd3m-g-eu-cbox/?sort=priceAsc"
DEFAULT_EKATALOG_URL = "https://ek.ua/ua/prices/ecoflow-delta-3-max/"

DEFAULT_TELEGRAM_TEMPLATES = {
    "change_message": "<b>⚡ {{product}} · {{source}} — price changes</b>\n\n{{changes}}\n\n<b>📊 Current TOP</b>\n{{top}}",
    "initial_message": "<b>✅ {{product}} · {{source}} — first snapshot</b>\n\n{{top}}",
    "check_message": "<b>✅ {{product}} · {{source}} — check</b>\n\n{{top}}",
    "error_message": "<b>⚠️ {{product}} · {{source}} — error</b>\n\n{{error}}",
    "threshold_message": "<b>🎯 {{product}} — price alert</b>\n\n{{thresholds}}\n\nBest now: {{cheapest_shop_link}} — <b>{{cheapest_price}}</b> · {{source}}",
    "top_row": "{{rank}}. {{shop_link}} — <b>{{price}}</b>",
    "price_change_row": "{{arrow}} {{shop_link}} — <b>{{old_price}}</b> → <b>{{new_price}}</b> · <b>{{delta}} ({{percent}})</b>{{#if rank_changed}} · {{rank_change}}{{/if}}",
    "new_entry_row": "• {{shop_link}} — <b>{{price}}</b> · {{rank_change}}",
    "rank_change_row": "• {{shop_link}} — <b>{{price}}</b> · {{rank_change}}",
    "out_entry_row": "• {{shop_link}} — <b>{{price}}</b> · {{rank_change}}",
    "change_section": "<b>{{icon}} {{section}} ({{count}}):</b>\n{{items}}",
}

UK_DEFAULT_TELEGRAM_TEMPLATES = {
    **DEFAULT_TELEGRAM_TEMPLATES,
    "change_message": "<b>⚡ {{product}} · {{source}} — зміни цін</b>\n\n{{changes}}\n\n<b>📊 Поточний TOP</b>\n{{top}}",
    "initial_message": "<b>✅ {{product}} · {{source}} — перший знімок</b>\n\n{{top}}",
    "check_message": "<b>✅ {{product}} · {{source}} — перевірка</b>\n\n{{top}}",
    "error_message": "<b>⚠️ {{product}} · {{source}} — помилка</b>\n\n{{error}}",
    "threshold_message": "<b>🎯 {{product}} — цінова подія</b>\n\n{{thresholds}}\n\nНайкраща зараз: {{cheapest_shop_link}} — <b>{{cheapest_price}}</b> · {{source}}",
}

# Built-in templates shipped by earlier releases. A saved template that still equals
# one of these exactly is upgraded to the current built-in wording on load.
LEGACY_BUILTIN_TEMPLATE_UPGRADES = {
    "<b>⚡ {{product}} · {{source}} — price changes</b>\n{{changes}}\n<b>📊 Current TOP</b>\n{{top}}": DEFAULT_TELEGRAM_TEMPLATES["change_message"],
    "<b>✅ {{product}} · {{source}} — first snapshot</b>\n{{top}}": DEFAULT_TELEGRAM_TEMPLATES["initial_message"],
    "<b>✅ {{product}} · {{source}} — check</b>\n{{top}}": DEFAULT_TELEGRAM_TEMPLATES["check_message"],
    "<b>⚠️ {{product}} · {{source}} — error</b>\n{{error}}": DEFAULT_TELEGRAM_TEMPLATES["error_message"],
    "<b>🎯 {{product}} — price alert</b>\n{{thresholds}}\nBest now: {{cheapest_shop_link}} — <b>{{cheapest_price}}</b> · {{source}}": DEFAULT_TELEGRAM_TEMPLATES["threshold_message"],
    "<b>⚡ {{product}} · {{source}} — зміни цін</b>\n{{changes}}\n<b>📊 Поточний TOP</b>\n{{top}}": UK_DEFAULT_TELEGRAM_TEMPLATES["change_message"],
    "<b>✅ {{product}} · {{source}} — перший знімок</b>\n{{top}}": UK_DEFAULT_TELEGRAM_TEMPLATES["initial_message"],
    "<b>✅ {{product}} · {{source}} — перевірка</b>\n{{top}}": UK_DEFAULT_TELEGRAM_TEMPLATES["check_message"],
    "<b>⚠️ {{product}} · {{source}} — помилка</b>\n{{error}}": UK_DEFAULT_TELEGRAM_TEMPLATES["error_message"],
    "<b>🎯 {{product}} — цінова подія</b>\n{{thresholds}}\nНайкраща зараз: {{cheapest_shop_link}} — <b>{{cheapest_price}}</b> · {{source}}": UK_DEFAULT_TELEGRAM_TEMPLATES["threshold_message"],
    "<b>⚡ {{product}} · {{source}} — price changes</b>\n\n{{changes}}\n\n<b>📊 Current TOP</b>\n{{top}}": DEFAULT_TELEGRAM_TEMPLATES["change_message"],
    "<b>✅ {{product}} · {{source}} — first snapshot</b>\n\n{{top}}": DEFAULT_TELEGRAM_TEMPLATES["initial_message"],
    "<b>✅ {{product}} · {{source}} — check</b>\n\n{{top}}": DEFAULT_TELEGRAM_TEMPLATES["check_message"],
    "<b>🎯 {{product}} — price alert</b>\n\n{{thresholds}}\n\nBest now: {{cheapest_shop_link}} — <b>{{cheapest_price}}</b> [{{source}}]": DEFAULT_TELEGRAM_TEMPLATES["threshold_message"],
    "<b>⚡ {{product}} · {{source}} — зміни цін</b>\n\n{{changes}}\n\n<b>📊 Поточний TOP</b>\n{{top}}": UK_DEFAULT_TELEGRAM_TEMPLATES["change_message"],
    "<b>✅ {{product}} · {{source}} — перший знімок</b>\n\n{{top}}": UK_DEFAULT_TELEGRAM_TEMPLATES["initial_message"],
    "<b>✅ {{product}} · {{source}} — перевірка</b>\n\n{{top}}": UK_DEFAULT_TELEGRAM_TEMPLATES["check_message"],
}

TELEGRAM_TEMPLATE_LABELS = {
    "change_message": "Change alert — whole message",
    "initial_message": "First snapshot — whole message",
    "check_message": "Every-check TOP — whole message",
    "error_message": "Error — whole message",
    "threshold_message": "Threshold alert — whole message",
    "top_row": "TOP row",
    "price_change_row": "Price-change row",
    "new_entry_row": "New-in-TOP row",
    "rank_change_row": "Rank-only row",
    "out_entry_row": "Out-of-TOP row",
    "change_section": "Change section",
}

TELEGRAM_TEMPLATE_PLACEHOLDERS = {
    "change_message": "{{product}}  {{source}}  {{source_short}}  {{product_url}}  {{has_changes}}  {{has_top}}  {{changes}}  {{change_count}}  {{top}}  {{top_count}}  {{cheapest_shop}}  {{cheapest_shop_link}}  {{cheapest_price}}  {{date}}  {{time}}  {{timestamp}}  {{app}}  {{version}}",
    "initial_message": "{{product}}  {{source}}  {{source_short}}  {{product_url}}  {{has_top}}  {{top}}  {{top_count}}  {{cheapest_shop}}  {{cheapest_shop_link}}  {{cheapest_price}}  {{date}}  {{time}}  {{timestamp}}  {{app}}  {{version}}",
    "check_message": "{{product}}  {{source}}  {{source_short}}  {{product_url}}  {{has_top}}  {{top}}  {{top_count}}  {{cheapest_shop}}  {{cheapest_shop_link}}  {{cheapest_price}}  {{date}}  {{time}}  {{timestamp}}  {{app}}  {{version}}",
    "error_message": "{{product}}  {{source}}  {{source_short}}  {{product_url}}  {{has_error}}  {{error}}  {{date}}  {{time}}  {{timestamp}}  {{app}}  {{version}}",
    "threshold_message": "{{product}}  {{source}}  {{source_short}}  {{product_url}}  {{thresholds}}  {{top}}  {{top_count}}  {{cheapest_shop}}  {{cheapest_shop_link}}  {{cheapest_price}}  {{date}}  {{time}}  {{timestamp}}  {{app}}  {{version}}",
    "top_row": "{{rank}}  {{shop}}  {{shop_link}}  {{shop_url}}  {{price}}  {{price_value}}  {{source}}  {{source_short}}",
    "price_change_row": "{{price_changed}}  {{rank_changed}}  {{arrow}}  {{shop}}  {{shop_link}}  {{shop_url}}  {{old_price}}  {{new_price}}  {{old_price_value}}  {{new_price_value}}  {{delta}}  {{delta_value}}  {{percent}}  {{percent_value}}  {{rank_old}}  {{rank_new}}  {{rank_change}}  {{source}}  {{source_short}}",
    "new_entry_row": "{{new_shop}}  {{shop}}  {{shop_link}}  {{shop_url}}  {{price}}  {{price_value}}  {{rank_new}}  {{rank_change}}  {{source}}  {{source_short}}",
    "rank_change_row": "{{rank_changed}}  {{shop}}  {{shop_link}}  {{shop_url}}  {{price}}  {{price_value}}  {{rank_old}}  {{rank_new}}  {{rank_change}}  {{source}}  {{source_short}}",
    "out_entry_row": "{{out_shop}}  {{shop}}  {{shop_link}}  {{shop_url}}  {{price}}  {{price_value}}  {{rank_old}}  {{rank_change}}  {{source}}  {{source_short}}",
    "change_section": "{{icon}}  {{section}}  {{count}}  {{items}}",
}

# Rich metadata used by Template Editor's placeholder browser. The engine still
# performs literal {{token}} replacement, so adding metadata is UI-only and safe.
TELEGRAM_PLACEHOLDER_DESCRIPTIONS = {
    "product": ("Product", "Product name", "EcoFlow DELTA 3 Max"),
    "source": ("Source", "Full source name", "Hotline"),
    "source_short": ("Source", "Source label (legacy placeholder)", "Hotline"),
    "product_url": ("Product", "Product page URL being monitored", "https://hotline.ua/.../?sort=priceAsc"),
    "changes": ("Blocks", "Rendered grouped change blocks", "💸 Price... / 🆕 New in TOP..."),
    "change_count": ("Changes", "Total changed/new/out/rank events in this alert", "3"),
    "top": ("Blocks", "Rendered current TOP block", "1. Shop — 58 000 грн"),
    "top_count": ("TOP", "Number of rows in the current TOP", "5"),
    "cheapest_shop": ("TOP", "Shop at rank #1", "GameZone"),
    "cheapest_shop_link": ("TOP", "Clickable rank #1 shop name", "GameZone"),
    "cheapest_price": ("TOP", "Formatted rank #1 price", "58 000 грн"),
    "date": ("Time", "Local date of message generation", "2026-08-15"),
    "time": ("Time", "Local time of message generation", "16:35:12"),
    "timestamp": ("Time", "Local date/time with timezone", "2026-08-15 16:35:12 +0300"),
    "app": ("App", "Application name", "Price Monitor"),
    "version": ("App", "Application version", "3.0.20"),
    "error": ("Error", "Error message text", "Source temporarily unavailable"),
    "thresholds": ("Threshold", "Rendered target/drop/historical-low alert lines", "🎯 Target reached: 55 000 грн"),
    "has_top": ("Conditional", "True when the current TOP has rows; use with {{#if has_top}}", "True"),
    "has_changes": ("Conditional", "True when a change message contains changes", "True"),
    "has_error": ("Conditional", "True in error messages", "True"),
    "price_changed": ("Conditional", "True inside a price-change row", "True"),
    "rank_changed": ("Conditional", "True when rank moved", "True"),
    "new_shop": ("Conditional", "True inside a new-in-TOP row", "True"),
    "out_shop": ("Conditional", "True inside an out-of-TOP row", "True"),
    "rank": ("TOP row", "Current rank in TOP", "1"),
    "shop": ("Seller", "Seller name as plain escaped text", "Ready2Play"),
    "shop_link": ("Seller", "Clickable seller name using the offer URL", "Ready2Play"),
    "shop_url": ("Seller", "Raw offer URL", "https://hotline.ua/go/price/.../"),
    "price": ("Price", "Formatted price with currency", "58 825 грн"),
    "price_value": ("Price", "Raw integer price without currency", "58825"),
    "arrow": ("Changes", "Price direction marker", "⬇️"),
    "old_price": ("Price", "Formatted previous price", "58 825 грн"),
    "new_price": ("Price", "Formatted current price", "57 990 грн"),
    "old_price_value": ("Price", "Previous integer price", "58825"),
    "new_price_value": ("Price", "Current integer price", "57990"),
    "delta": ("Changes", "Formatted absolute price delta", "−835 грн"),
    "delta_value": ("Changes", "Signed integer price delta", "-835"),
    "percent": ("Changes", "Formatted percentage delta", "−1,42%"),
    "percent_value": ("Changes", "Signed percentage number without %", "-1.42"),
    "rank_old": ("Ranking", "Previous TOP rank; — if not present", "5"),
    "rank_new": ("Ranking", "Current TOP rank; — if not present", "3"),
    "rank_change": ("Ranking", "Human-readable rank transition", "#5 → #3 (↑ 2)"),
    "icon": ("Section", "Section icon", "💸"),
    "section": ("Section", "Section title", "Ціна"),
    "count": ("Section", "Number of rows in the section", "2"),
    "items": ("Section", "Rendered rows inside this section", "• Shop — 58 000 грн"),
}



def normalize_telegram_templates(raw) -> dict[str, str]:
    """Merge saved templates with defaults and cap pathological template sizes."""
    out = dict(DEFAULT_TELEGRAM_TEMPLATES)
    if isinstance(raw, dict):
        for key in out:
            value = raw.get(key)
            if isinstance(value, str) and value.strip():
                out[key] = LEGACY_BUILTIN_TEMPLATE_UPGRADES.get(value, value)[:12000]
    return out


def _clean_template_version_name(name: str) -> str:
    name = re.sub(r"\s+", " ", str(name or "")).strip()
    return (name or "Template backup")[:80]


def _template_version_slug(name: str) -> str:
    slug = re.sub(r"[^0-9A-Za-zА-Яа-яІіЇїЄє_-]+", "_", _clean_template_version_name(name)).strip("_")
    return (slug or "template")[:48]


def save_telegram_template_version(name: str, templates: dict[str, str]) -> Path:
    """Persist a named snapshot of the whole Telegram template set.

    Versions live under portable data/template_versions, therefore Diagnostics ->
    Backup all data automatically includes every saved template version.
    """
    TEMPLATE_VERSIONS_DIR.mkdir(parents=True, exist_ok=True)
    clean_name = _clean_template_version_name(name)
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    base = f"{stamp}_{_template_version_slug(clean_name)}"
    path = TEMPLATE_VERSIONS_DIR / f"{base}.json"
    n = 2
    while path.exists():
        path = TEMPLATE_VERSIONS_DIR / f"{base}_{n}.json"
        n += 1
    payload = {
        "format": "PriceMonitorTelegramTemplateVersion",
        "format_version": 1,
        "name": clean_name,
        "created_at": now_str(),
        "app_version": APP_VERSION,
        "templates": normalize_telegram_templates(templates),
    }
    write_text_atomic(path, json.dumps(payload, ensure_ascii=False, indent=2))
    return path


def read_telegram_template_version(path: Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    if raw.get("format") != "PriceMonitorTelegramTemplateVersion":
        raise ValueError("Not a Price Monitor Telegram template version")
    if int(raw.get("format_version", 0) or 0) != 1:
        raise ValueError("Unsupported template version format")
    return {
        "name": _clean_template_version_name(raw.get("name", Path(path).stem)),
        "created_at": str(raw.get("created_at", "")),
        "app_version": str(raw.get("app_version", "")),
        "templates": normalize_telegram_templates(raw.get("templates")),
    }


def list_telegram_template_versions() -> list[dict]:
    TEMPLATE_VERSIONS_DIR.mkdir(parents=True, exist_ok=True)
    items: list[dict] = []
    for path in TEMPLATE_VERSIONS_DIR.glob("*.json"):
        try:
            data = read_telegram_template_version(path)
            data["path"] = path
            data["mtime"] = path.stat().st_mtime
            items.append(data)
        except Exception as e:
            log(f"Skipping unreadable template version {path.name}: {e}")
    items.sort(key=lambda x: float(x.get("mtime", 0)), reverse=True)
    return items


def rename_telegram_template_version(path: Path, new_name: str) -> None:
    path = Path(path)
    raw = json.loads(path.read_text(encoding="utf-8"))
    if raw.get("format") != "PriceMonitorTelegramTemplateVersion":
        raise ValueError("Not a Price Monitor Telegram template version")
    raw["name"] = _clean_template_version_name(new_name)
    raw["renamed_at"] = now_str()
    write_text_atomic(path, json.dumps(raw, ensure_ascii=False, indent=2))


DEFAULT_SETTINGS = {
    "targets": [
        {"id": "eco-h", "enabled": True, "notify": True, "name": "EcoFlow DELTA 3 Max", "url": DEFAULT_HOTLINE_URL, "source": "hotline"},
        {"id": "eco-ek", "enabled": True, "notify": True, "name": "EcoFlow DELTA 3 Max", "url": DEFAULT_EKATALOG_URL, "source": "ekatalog"},
    ],
    "interval_minutes": 15,
    "top_n": 5,
    "language": "en",
    "browser_channel": "msedge",
    "browser_headless": True,
    "browser_light_mode": True,
    "browser_navigation_timeout_seconds": 45,
    "source_retry_count": 1,
    "source_retry_delay_seconds": 3,
    "autostart": True,
    "start_in_tray": True,
    "run_update_on_startup": True,
    "local_notifications_enabled": True,
    "notify_on_price_change": True,
    "notify_on_top_change": True,
    "notify_min_change_abs": 100,
    "notify_min_change_percent": 0.3,
    "telegram_enabled": False,
    "telegram_bot_token": "",
    "telegram_chat_id": "",
    # Optional credentials used ONLY by Template Editor -> Send Preview.
    "telegram_template_test_bot_token": "",
    "telegram_template_test_chat_id": "",
    "telegram_notify_errors": True,
    "telegram_notify_every_check": False,
    "telegram_skip_unchanged": True,
    "telegram_notify_initial": True,
    "telegram_compact_mode": True,
    "telegram_templates": dict(DEFAULT_TELEGRAM_TEMPLATES),
    "products": [],
    "seller_aliases": {},
    "telegram_digest_mode": False,
    "quiet_hours_enabled": False,
    "quiet_hours_start": "23:00",
    "quiet_hours_end": "08:00",
    "quiet_hours_critical_bypass": True,
    "update_manifest_url": "",
    "save_debug_html_on_error": True,
    "challenge_wait_seconds": 35,
    "ekatalog_browser_wait_seconds": 8,
    "ekatalog_browser_load_more_wait_seconds": 7,
    "ekatalog_browser_max_load_more_clicks": 12,
    "ekatalog_browser_model_timeout_seconds": 55,
    "update_check_frequency": "daily",
    "update_auto_install": False,
}


@dataclass(frozen=True)
class Offer:
    shop: str
    price: int
    url: str = ""
    source: str = "hotline"

    @property
    def shop_key(self) -> str:
        return seller_match_key(self.shop)

    @property
    def key(self) -> str:
        return f"{self.source}:{self.shop_key}"


def now_str() -> str:
    return datetime.now().astimezone().strftime("%Y-%m-%d %H:%M:%S %z")


LOG_MAX_BYTES = 2_000_000


def log(message: str) -> None:
    line = f"[{now_str()}] {message}"
    try:
        # Keep the log small: when it passes ~2 MB it becomes monitor.log.1 (one generation kept).
        if LOG_FILE.exists() and LOG_FILE.stat().st_size > LOG_MAX_BYTES:
            try:
                LOG_FILE.replace(LOG_FILE.with_name(LOG_FILE.name + ".1"))
            except OSError:
                pass
        with LOG_FILE.open("a", encoding="utf-8") as f:
            f.write(line + "\n")
    except Exception:
        pass


class DataFileError(RuntimeError):
    """A data file exists but cannot be opened (locked or no access)."""


def write_text_atomic(path: Path, text: str) -> None:
    """Write a data file so that a crash or power loss never leaves it half-written.

    Windows refuses to replace a file while another thread, an antivirus or Excel has it
    open, so the replace is retried for about a second.
    """
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f"{path.name}.{threading.get_ident()}.tmp")
    try:
        with tmp.open("w", encoding="utf-8") as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        for attempt in range(8):
            try:
                os.replace(tmp, path)
                return
            except PermissionError:
                if attempt == 7:
                    raise
                time.sleep(0.05 * (attempt + 1))
    finally:
        with contextlib.suppress(OSError):
            tmp.unlink(missing_ok=True)


def _set_corrupt_file_aside(path: Path, error: Exception) -> None:
    kept = path.with_name(f"{path.stem}.corrupt-{datetime.now():%Y%m%d-%H%M%S}{path.suffix}")
    try:
        path.replace(kept)
        log(f"{path.name} is damaged ({error}); kept as {kept.name}")
    except OSError as e:
        log(f"{path.name} is damaged ({error}) and could not be renamed: {e}")


def _read_json(path: Path, *, strict: bool = False) -> dict:
    """Read a JSON object; {} when the file is missing or damaged (a damaged file is kept aside).

    A file that is only locked for a moment is retried. If it stays unreadable, ``strict``
    raises DataFileError so the caller does not overwrite good data with defaults.
    """
    error: Optional[Exception] = None
    for attempt in range(6):
        try:
            if not path.exists():
                return {}
            data = json.loads(path.read_text(encoding="utf-8"))
            if not isinstance(data, dict):
                raise ValueError("not a JSON object")
            return data
        except OSError as e:
            error = e
            time.sleep(0.05 * (attempt + 1))
        except ValueError as e:  # includes JSON and UTF-8 decoding errors
            _set_corrupt_file_aside(path, e)
            return {}
    log(f"Could not read {path}: {error}")
    if strict:
        raise DataFileError(f"{path.name}: {error}")
    return {}


def detect_source(url: str) -> str:
    try:
        host = (urlsplit(normalize_url(url or "")).hostname or "").lower()
    except Exception:
        host = ""
    if host == "hotline.ua" or host.endswith(".hotline.ua"):
        return "hotline"
    if host == "ek.ua" or host.endswith(".ek.ua"):
        return "ekatalog"
    raise ValueError(tr_app("Only product links from Hotline.ua and E-Katalog (ek.ua) are supported",
                            "Підтримуються лише посилання товарів Hotline.ua та E-Katalog (ek.ua)"))


def target_id_for_url(url: str) -> str:
    normalized = normalize_url((url or "").strip())
    return "t_" + hashlib.sha1(normalized.encode("utf-8", errors="ignore")).hexdigest()[:14]


def derive_target_name(url: str) -> str:
    try:
        parts = [urllib.parse.unquote(x) for x in urlsplit(url).path.split("/") if x]
        ignored = {"ua", "prices", "price", "ek-item.php"}
        candidates = [x for x in parts if x.lower() not in ignored]
        slug = candidates[-1] if candidates else (urlsplit(url).hostname or "Product")
        slug = re.sub(r"\.html?$", "", slug, flags=re.I)
        slug = re.sub(r"[-_]+", " ", slug)
        slug = re.sub(r"\s+", " ", slug).strip()
        slug = slug[:1].upper() + slug[1:] if slug else slug
        return trim(slug[:100], 100) or "Product"
    except Exception:
        return "Product"


def normalize_target(raw: dict) -> dict:
    url = normalize_url(str(raw.get("url") or "").strip())
    source = detect_source(url)
    name = trim(str(raw.get("name") or "").strip(), 100) or derive_target_name(url)
    target_id = str(raw.get("id") or "").strip() or target_id_for_url(url)
    return {
        "id": target_id,
        "product_id": str(raw.get("product_id") or "").strip(),
        "enabled": bool(raw.get("enabled", True)),
        "notify": bool(raw.get("notify", True)),
        "name": name,
        "url": url,
        "source": source,
    }


def normalize_targets(raw_targets) -> list[dict]:
    out: list[dict] = []
    seen_urls: set[str] = set()
    seen_ids: set[str] = set()
    for raw in raw_targets if isinstance(raw_targets, list) else []:
        if not isinstance(raw, dict):
            continue
        try:
            item = normalize_target(raw)
        except Exception as e:
            log(f"Skipping invalid target in settings: {e}")
            continue
        if item["url"] in seen_urls:
            continue
        if item["id"] in seen_ids:
            item["id"] = target_id_for_url(item["url"])
        seen_urls.add(item["url"]); seen_ids.add(item["id"])
        out.append(item)
    return out


def _read_saved_settings() -> dict:
    if not SETTINGS_FILE.exists():
        return _read_json(BUNDLED_SETTINGS_FILE)
    raw = _read_json(SETTINGS_FILE, strict=True)
    if raw:
        return raw
    # Damaged file: go back to the last good copy instead of silently starting from defaults.
    raw = _read_json(SETTINGS_BACKUP_FILE)
    if raw:
        log("Settings were restored from settings.json.bak")
        write_text_atomic(SETTINGS_FILE, json.dumps(raw, ensure_ascii=False, indent=2))
        return raw
    log("Settings could not be recovered; starting with defaults")
    return _read_json(BUNDLED_SETTINGS_FILE)


def load_settings() -> dict:
    raw = _read_saved_settings()
    settings = DEFAULT_SETTINGS.copy()
    settings.update(raw)
    settings["telegram_templates"] = normalize_telegram_templates(raw.get("telegram_templates"))
    templates = settings["telegram_templates"]
    # Untouched built-in templates follow the selected UI language.
    if all(templates.get(key) in {DEFAULT_TELEGRAM_TEMPLATES[key], UK_DEFAULT_TELEGRAM_TEMPLATES[key]} for key in DEFAULT_TELEGRAM_TEMPLATES):
        settings["telegram_templates"] = dict(UK_DEFAULT_TELEGRAM_TEMPLATES if language_code(settings) == "uk" else DEFAULT_TELEGRAM_TEMPLATES)
    # v1.x -> v2 migration: the old app had exactly one Hotline and one E-Katalog URL.
    if "targets" not in raw:
        migrated = []
        hu = str(raw.get("url") or DEFAULT_HOTLINE_URL).strip()
        eu = str(raw.get("ekatalog_url") or DEFAULT_EKATALOG_URL).strip()
        if hu:
            migrated.append({"enabled": bool(raw.get("hotline_enabled", True)), "name": "EcoFlow DELTA 3 Max", "url": hu})
        if eu:
            migrated.append({"enabled": bool(raw.get("ekatalog_enabled", True)), "name": "EcoFlow DELTA 3 Max", "url": eu})
        settings["targets"] = normalize_targets(migrated)
        log(f"Migrated v1.x source settings to {len(settings['targets'])} Price Monitor targets")
    else:
        settings["targets"] = normalize_targets(raw.get("targets"))
    if not settings["targets"]:
        settings["targets"] = normalize_targets(DEFAULT_SETTINGS["targets"])
    # v3 model: one logical Product may contain several source URLs. Keep the
    # proven v2 target/source records internally, but attach them to product_id.
    settings["targets"], settings["products"] = ensure_product_model(settings["targets"], raw.get("products", settings.get("products")))
    settings["seller_aliases"] = parse_seller_aliases(raw.get("seller_aliases", settings.get("seller_aliases", {})))
    for legacy_key in ("show_browser_when_verification_needed",):
        settings.pop(legacy_key, None)
    set_app_language(settings)
    return settings


def save_settings(settings: dict) -> None:
    text = json.dumps(settings, ensure_ascii=False, indent=2)
    write_text_atomic(SETTINGS_FILE, text)
    set_app_language(settings)
    try:
        write_text_atomic(SETTINGS_BACKUP_FILE, text)
    except OSError as e:
        log(f"Could not update settings.json.bak: {e}")


def load_state(*, strict: bool = False) -> dict:
    return _read_json(STATE_FILE, strict=strict)


def save_state(state: dict) -> None:
    write_text_atomic(STATE_FILE, json.dumps(state, ensure_ascii=False, indent=2))


def _backup_manifest() -> dict:
    # Active Telegram templates and preview-bot settings are stored in
    # data/settings.json. Named template snapshots live in
    # data/template_versions/*.json. create_data_backup archives the whole data
    # tree, so both are part of every full backup and Restore backup restores them.
    try:
        template_version_count = len(list(TEMPLATE_VERSIONS_DIR.glob("*.json")))
    except Exception:
        template_version_count = 0
    return {
        "format": "PriceMonitorBackup",
        "format_version": 1,
        "app_version": APP_VERSION,
        "created_at": now_str(),
        "data_directory": "data",
        "includes_telegram_templates": True,
        "telegram_template_version_count": template_version_count,
    }


def create_data_backup(destination: Path) -> Path:
    """Create a complete portable runtime backup as a ZIP archive."""
    destination = Path(destination)
    destination.parent.mkdir(parents=True, exist_ok=True)
    tmp = destination.with_suffix(destination.suffix + ".tmp")
    if tmp.exists():
        tmp.unlink()
    with zipfile.ZipFile(tmp, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as zf:
        zf.writestr("backup_manifest.json", json.dumps(_backup_manifest(), ensure_ascii=False, indent=2))
        if APP_DIR.exists():
            for path in sorted(APP_DIR.rglob("*")):
                # Debug pages can hold site session data and are large; they are not user data.
                if not path.is_file() or path.suffix == ".tmp" or path.name.startswith("debug-") or path in (tmp, destination):
                    continue
                rel = path.relative_to(APP_DIR).as_posix()
                zf.write(path, f"data/{rel}")
    tmp.replace(destination)
    return destination


def _safe_backup_member(name: str) -> Optional[Path]:
    """Return a safe path relative to data/ or None for non-data members."""
    posix = PurePosixPath(name)
    if not posix.parts or posix.parts[0] != "data":
        return None
    rel = PurePosixPath(*posix.parts[1:])
    if not rel.parts or any(part in ("", ".", "..") for part in rel.parts):
        return None
    return Path(*rel.parts)


MAX_RESTORE_BYTES = 2 * 1024 ** 3


def _swap_in_data_dir(staged: Path) -> None:
    """Replace data/ with ``staged``. The current data is moved aside first and put back on any failure."""
    old = APP_DIR.with_name(f"{APP_DIR.name}.old-{datetime.now():%Y%m%d-%H%M%S}")
    moved = False
    if APP_DIR.exists():
        for attempt in range(8):
            try:
                APP_DIR.rename(old)
                moved = True
                break
            except PermissionError as e:
                if attempt == 7:
                    raise RuntimeError(tr_app(
                        f"A file in the data folder is open in another program (for example Excel). Close it and try again. ({e})",
                        f"Файл у папці даних відкрито в іншій програмі (наприклад, Excel). Закрий його та спробуй ще раз. ({e})")) from e
                time.sleep(0.1 * (attempt + 1))
    try:
        shutil.copytree(staged, APP_DIR, dirs_exist_ok=True)
    except Exception:
        if moved:
            shutil.rmtree(APP_DIR, ignore_errors=True)
            if APP_DIR.exists():
                shutil.copytree(old, APP_DIR, dirs_exist_ok=True)
            else:
                old.rename(APP_DIR)
        raise
    if moved:
        shutil.rmtree(old, ignore_errors=True)


def restore_data_backup(source_zip: Path) -> int:
    """Replace the portable runtime data directory with a validated backup."""
    source_zip = Path(source_zip)
    with zipfile.ZipFile(source_zip, "r") as zf:
        try:
            manifest = json.loads(zf.read("backup_manifest.json").decode("utf-8"))
        except Exception as e:
            raise ValueError(f"Invalid Price Monitor backup: manifest missing or unreadable ({e})") from e
        if manifest.get("format") != "PriceMonitorBackup":
            raise ValueError("This ZIP is not a Price Monitor full-data backup")
        if int(manifest.get("format_version", 0) or 0) != 1:
            raise ValueError("Unsupported Price Monitor backup format")
        if sum(info.file_size for info in zf.infolist()) > MAX_RESTORE_BYTES:
            raise ValueError("The backup is too large to be a Price Monitor backup")

        with tempfile.TemporaryDirectory(prefix="pm-restore-", dir=str(WORK_DIR)) as td:
            staged = Path(td) / "data"
            staged.mkdir(parents=True, exist_ok=True)
            restored = 0
            for info in zf.infolist():
                if info.is_dir():
                    continue
                rel = _safe_backup_member(info.filename)
                if rel is None:
                    continue
                dest = staged / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                with zf.open(info, "r") as src_f, dest.open("wb") as dst_f:
                    shutil.copyfileobj(src_f, dst_f)
                restored += 1
            if restored == 0:
                raise ValueError("Backup contains no runtime data files")

            # Replace all runtime data so Restore is a true point-in-time restore.
            _swap_in_data_dir(staged)
            TEMPLATE_VERSIONS_DIR.mkdir(parents=True, exist_ok=True)
            return restored


_SOURCE_HOST = r"(?:[a-z0-9-]+\.)*(?:hotline\.ua|ek\.ua)"
_BARE_SOURCE_URL_RE = re.compile(rf"^(?://)?{_SOURCE_HOST}(?=[/?#]|$)", re.I)


def normalize_url(url: str) -> str:
    """Normalize product URLs and force Hotline cheapest-first sorting.

    A link copied without its scheme gets https://, and http:// links to the supported
    sites are upgraded, so pages are never fetched unencrypted.

    For any Hotline product URL, preserve existing query parameters but always
    set sort=priceAsc. This makes a pasted bare URL such as
    https://hotline.ua/ua/.../product/ become .../product/?sort=priceAsc.
    """
    if not url:
        return ""
    try:
        raw = url.strip()
        if _BARE_SOURCE_URL_RE.match(raw):
            raw = "https://" + raw.lstrip("/")
        parts = urlsplit(raw)
        scheme = parts.scheme or "https"
        netloc = parts.netloc
        path = parts.path
        query = parts.query
        host = (parts.hostname or "").lower()
        if scheme.lower() == "http" and parts.port is None and re.fullmatch(_SOURCE_HOST, host):
            scheme = "https"
        if host == "hotline.ua" or host.endswith(".hotline.ua"):
            pairs = urllib.parse.parse_qsl(query, keep_blank_values=True)
            pairs = [(k, v) for k, v in pairs if k.lower() != "sort"]
            pairs.append(("sort", "priceAsc"))
            query = urllib.parse.urlencode(pairs, doseq=True)
        return urlunsplit((scheme, netloc, path, query, ""))
    except Exception:
        return url


def snapshot_id(offers: list[Offer]) -> str:
    payload = "|".join(f"{o.key}:{o.price}" for o in offers)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def price_state_id(offers: list[Offer]) -> str:
    """Price/shop signature that ignores rank/order and URLs.

    Used only for Telegram de-duplication. If the same shops still have the same
    prices but their order changes, this signature stays the same.
    """
    payload = "|".join(sorted(f"{o.key}:{o.price}" for o in offers))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def fmt_price(price: int) -> str:
    return f"{price:,}".replace(",", " ") + " грн"


def fmt_signed_price_delta(delta: int) -> str:
    if delta == 0:
        return "0 грн"
    sign = "−" if delta < 0 else "+"
    return sign + f"{abs(delta):,}".replace(",", " ") + " грн"


def fmt_signed_percent(value: float) -> str:
    if abs(value) < 0.005:
        return "0,00%"
    sign = "−" if value < 0 else "+"
    body = f"{abs(value):.2f}".replace(".", ",")
    return f"{sign}{body}%"


def rank_change_text(old_rank: int | None, new_rank: int | None) -> str:
    if old_rank is None and new_rank is not None:
        return f"NEW → #{new_rank}"
    if old_rank is not None and new_rank is None:
        return f"#{old_rank} → OUT"
    if old_rank is None or new_rank is None:
        return "—"
    if old_rank == new_rank:
        # No movement: callers can omit the ranking fragment completely.
        return ""
    moved = old_rank - new_rank
    direction = "↑" if moved > 0 else "↓"
    return f"#{old_rank} → #{new_rank} ({direction} {abs(moved)})"


def trim(s: str, n: int = 80) -> str:
    s = re.sub(r"\s+", " ", (s or "")).strip()
    return s if len(s) <= n else s[: n - 1] + "…"


def source_label(source: str) -> str:
    return {"hotline": "Hotline", "ekatalog": "E-Katalog"}.get(source, source)


def source_short(source: str) -> str:
    # Retained as a template compatibility alias; compact codes were retired in v3.0.12.
    return source_label(source)


def canonicalize_offers(offers: list[Offer], aliases_raw: Any) -> list[Offer]:
    aliases = parse_seller_aliases(aliases_raw)
    out: list[Offer] = []
    seen: dict[tuple[str, str], Offer] = {}
    for offer in offers:
        shop = canonical_seller(offer.shop, aliases)
        item = Offer(shop=shop, price=int(offer.price), url=offer.url, source=offer.source)
        key = (item.source, item.shop_key)
        prev = seen.get(key)
        if prev is None or item.price < prev.price:
            seen[key] = item
    out = sorted(seen.values(), key=lambda o: (o.price, o.shop_key))
    return out


def product_interval_seconds(product: dict, settings: dict) -> float:
    try:
        minutes = product.get("interval_minutes")
        if minutes in (None, "", 0, "0"):
            minutes = settings.get("interval_minutes", 15)
        minutes = float(minutes)
    except Exception:
        minutes = float(settings.get("interval_minutes", 15) or 15)
    return max(30.0, min(minutes * 60.0, 30 * 24 * 3600.0))


def top_membership_or_rank_changed(old: list[Offer], new: list[Offer]) -> bool:
    old_keys = [o.shop_key for o in old]
    new_keys = [o.shop_key for o in new]
    return old_keys != new_keys


def common_shop_price_changed(old: list[Offer], new: list[Offer]) -> bool:
    om = {o.shop_key: o.price for o in old}; nm = {o.shop_key: o.price for o in new}
    return any(k in nm and nm[k] != v for k, v in om.items())


def price_change_meets_notification_threshold(old_price: int, new_price: int, settings: Optional[dict] = None) -> bool:
    """Return True when a normal price change reaches either configured minimum."""
    delta = abs(int(new_price) - int(old_price))
    percent = (delta / int(old_price) * 100.0) if int(old_price) else 0.0
    try: min_abs = max(0, int(float((settings or {}).get("notify_min_change_abs", 100) or 0)))
    except Exception: min_abs = 100
    try: min_percent = max(0.0, float(str((settings or {}).get("notify_min_change_percent", 0.3) or 0).replace(",", ".")))
    except Exception: min_percent = 0.3
    tests = []
    if min_abs > 0: tests.append(delta >= min_abs)
    if min_percent > 0: tests.append(percent >= min_percent)
    return any(tests) if tests else delta > 0


def significant_common_shop_price_changed(old: list[Offer], new: list[Offer], settings: Optional[dict] = None) -> bool:
    old_map = {o.shop_key: o.price for o in old}
    return any(
        o.shop_key in old_map
        and o.price != old_map[o.shop_key]
        and price_change_meets_notification_threshold(old_map[o.shop_key], o.price, settings)
        for o in new
    )


def best_price(offers: list[Offer]) -> Optional[int]:
    return min((o.price for o in offers if o.price > 0), default=None)


def product_combined_top(product_targets: list[dict], results: dict[str, list[Offer]], top_n: int) -> list[Offer]:
    # Bucket by target id rather than source name so a Product may contain more
    # than one URL from the same marketplace without silently dropping one.
    by_target: dict[str, list[Offer]] = {}
    for t in product_targets:
        offers = results.get(str(t.get("id")))
        if offers:
            by_target[str(t.get("id"))] = offers
    return combine_offers(by_target, top_n) if by_target else []


def product_template_set(settings: dict, product: Optional[dict] = None) -> dict[str, str]:
    if product and product.get("template_version"):
        wanted = str(product.get("template_version") or "").strip()
        try:
            for info in list_telegram_template_versions():
                path = Path(info.get("path") or "")
                if path.name == wanted or str(info.get("name") or "") == wanted:
                    return normalize_telegram_templates(read_telegram_template_version(path).get("templates"))
        except Exception as e:
            log(f"Could not load per-product template version {wanted!r}: {e}")
    templates = normalize_telegram_templates(settings.get("telegram_templates"))
    # Built-in defaults follow the application language. Exact custom templates
    # and named per-product versions remain untouched.
    if templates == DEFAULT_TELEGRAM_TEMPLATES or templates == UK_DEFAULT_TELEGRAM_TEMPLATES:
        return dict(UK_DEFAULT_TELEGRAM_TEMPLATES if language_code(settings) == "uk" else DEFAULT_TELEGRAM_TEMPLATES)
    return templates


def product_threshold_events(product: dict, previous_best: Optional[int], current_best: Optional[int], historical_low: Optional[int], settings: Optional[dict] = None) -> tuple[list[str], bool]:
    events: list[str] = []; critical = False
    if not current_best:
        return events, critical
    target = product.get("target_price")
    try: target = int(target) if target else None
    except Exception: target = None
    if target and current_best <= target and (previous_best is None or previous_best > target):
        label = tr(settings, "Target price reached", "Досягнуто цільову ціну")
        events.append(f"🎯 {label}: <b>{fmt_price(current_best)}</b> ≤ {fmt_price(target)}")
        critical = True
    if previous_best and previous_best > current_best:
        drop = previous_best - current_best
        pct = (drop / previous_best) * 100.0 if previous_best else 0.0
        try: abs_thr = int(product.get("notify_drop_abs") or 0)
        except Exception: abs_thr = 0
        try: pct_thr = float(product.get("notify_drop_percent") or 0)
        except Exception: pct_thr = 0.0
        if abs_thr > 0 and drop >= abs_thr:
            events.append(f"💸 {tr(settings, 'Drop threshold', 'Поріг зниження')}: <b>−{fmt_price(drop)}</b>")
            critical = True
        if pct_thr > 0 and pct >= pct_thr:
            events.append(f"📉 {tr(settings, 'Drop threshold', 'Поріг зниження')}: <b>−{pct:.2f}%</b>")
            critical = True
    if bool(product.get("notify_new_low", True)) and (historical_low is None or current_best < historical_low):
        if historical_low is not None:
            events.append(f"🏆 {tr(settings, 'New historical low', 'Новий історичний мінімум')}: <b>{fmt_price(current_best)}</b>")
            critical = True
    return events, critical


def suspicious_price_change(old: list[Offer], new: list[Offer], percent_threshold: float) -> tuple[bool, float]:
    a = best_price(old); b = best_price(new)
    try: threshold = float(percent_threshold)
    except Exception: threshold = 40.0
    if threshold <= 0 or not a or not b or a <= 0:
        return False, 0.0
    pct = abs(b - a) / a * 100.0
    return pct >= threshold, pct


def create_icon(badge: bool = False) -> Image.Image:
    """Tray icon; badge=True adds an orange dot meaning "update available"."""
    size = 64
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    d.rounded_rectangle((4, 4, 60, 60), radius=14, fill=(20, 112, 220, 255), outline=(255, 255, 255, 230), width=2)
    d.polygon([(35, 9), (18, 35), (30, 35), (25, 55), (47, 27), (35, 27)], fill=(255, 255, 255, 255))
    if badge:
        # Drawn at 4x and scaled down so the dot stays round at 16-32 px.
        big = Image.new("RGBA", (size * 4, size * 4), (0, 0, 0, 0))
        b = ImageDraw.Draw(big)
        b.ellipse((132, 0, 256, 124), fill=(255, 255, 255, 255))
        b.ellipse((146, 14, 242, 110), fill=(249, 115, 22, 255))
        img.alpha_composite(big.resize((size, size), Image.LANCZOS))
    return img


def enable_dpi_awareness() -> None:
    """Draw the window at the display's real resolution.

    Without this, Windows renders the app at 96 DPI and stretches the bitmap on scaled
    displays (125%, 150%…), which makes all text and images blurry. Call before any window exists.
    """
    if os.name != "nt":
        return
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)  # system DPI aware
    except Exception:
        try:
            ctypes.windll.user32.SetProcessDPIAware()
        except Exception:
            pass


def system_dpi() -> float:
    if os.name != "nt":
        return 96.0
    try:
        return float(ctypes.windll.user32.GetDpiForSystem())
    except Exception:
        try:
            hdc = ctypes.windll.user32.GetDC(0)
            dpi = ctypes.windll.gdi32.GetDeviceCaps(hdc, 90)  # LOGPIXELSY
            ctypes.windll.user32.ReleaseDC(0, hdc)
            return float(dpi or 96)
        except Exception:
            return 96.0


def ui_px(value: float) -> int:
    return pm_ui.px(value) if pm_ui is not None else int(value)


def configure_windows_app_identity() -> None:
    """Give the Tk window its own Windows identity instead of pythonw.exe."""
    if os.name != "nt":
        return
    try:
        ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID(WINDOWS_APP_ID)
    except Exception as e:
        log(f"Could not set Windows AppUserModelID: {e}")


def set_tk_window_icon(root) -> None:
    """Apply the Price Monitor icon to title bar/taskbar, including Win32 WM_SETICON."""
    if root is None:
        return
    if APP_ICON_ICO.exists():
        try:
            root.iconbitmap(default=str(APP_ICON_ICO))
        except Exception as e:
            log(f"Tk iconbitmap failed: {e}")
    if os.name != "nt" or not APP_ICON_ICO.exists():
        return
    try:
        root.update_idletasks()
        child_hwnd = int(root.winfo_id())
        hwnd = ctypes.windll.user32.GetParent(child_hwnd) or child_hwnd
        IMAGE_ICON = 1
        LR_LOADFROMFILE = 0x0010
        LR_DEFAULTSIZE = 0x0040
        WM_SETICON = 0x0080
        ICON_SMALL = 0
        ICON_BIG = 1
        hicon = ctypes.windll.user32.LoadImageW(None, str(APP_ICON_ICO), IMAGE_ICON, 0, 0, LR_LOADFROMFILE | LR_DEFAULTSIZE)
        if hicon:
            ctypes.windll.user32.SendMessageW(hwnd, WM_SETICON, ICON_SMALL, hicon)
            ctypes.windll.user32.SendMessageW(hwnd, WM_SETICON, ICON_BIG, hicon)
    except Exception as e:
        log(f"Win32 window icon failed: {e}")


_CSV_FORMULA_START = ("=", "+", "-", "@", "\t", "\r")


def csv_safe(value: object) -> str:
    """Stop Excel from running text that came from a web page (=, +, -, @ …) as a formula."""
    text = str(value if value is not None else "")
    return "'" + text if text.startswith(_CSV_FORMULA_START) else text


def csv_unsafe(value: str) -> str:
    """Undo csv_safe() when importing a file this app exported."""
    return value[1:] if value.startswith("'") and value[1:].startswith(_CSV_FORMULA_START) else value


HISTORY_BACKLOG_MAX = 5000
_HISTORY_BACKLOG: list[list] = []


def write_history(target: dict, offers: list[Offer]) -> bool:
    """Append a snapshot to the history CSV.

    Excel locks an open CSV. The rows then stay in memory and are written by a later check,
    so an open file costs neither the prices just read nor their place in the history.
    """
    ts = now_str()
    _HISTORY_BACKLOG.extend(
        [ts, target.get("id", ""), csv_safe(target.get("name", "")), offer.source, idx, csv_safe(offer.shop), offer.price, csv_safe(offer.url)]
        for idx, offer in enumerate(offers, 1))
    del _HISTORY_BACKLOG[:-HISTORY_BACKLOG_MAX]
    try:
        new_file = not HISTORY_FILE.exists() or HISTORY_FILE.stat().st_size == 0
        with HISTORY_FILE.open("a", newline="", encoding="utf-8-sig") as f:
            w = csv.writer(f, delimiter=";")
            if new_file:
                w.writerow(["timestamp", "target_id", "target_name", "source", "rank", "shop", "price_uah", "url"])
            w.writerows(_HISTORY_BACKLOG)
    except OSError as e:
        log(f"Price history is busy, {len(_HISTORY_BACKLOG)} row(s) will be written later: {e}")
        return False
    _HISTORY_BACKLOG.clear()
    return True


def set_autostart(enabled: bool) -> None:
    if os.name != "nt":
        return
    import winreg
    key_path = r"Software\Microsoft\Windows\CurrentVersion\Run"
    with winreg.OpenKey(winreg.HKEY_CURRENT_USER, key_path, 0, winreg.KEY_SET_VALUE) as key:
        # Remove legacy value so Windows never starts both the old and renamed monitor.
        try:
            winreg.DeleteValue(key, LEGACY_APP_NAME)
        except FileNotFoundError:
            pass
        if enabled:
            if IS_FROZEN:
                cmd = f'"{Path(sys.executable).resolve()}"'
            else:
                pythonw = Path(sys.executable)
                if pythonw.name.lower() == "python.exe":
                    candidate = pythonw.with_name("pythonw.exe")
                    if candidate.exists():
                        pythonw = candidate
                cmd = f'"{pythonw}" "{Path(__file__).resolve()}"'
            winreg.SetValueEx(key, APP_NAME, 0, winreg.REG_SZ, cmd)
        else:
            try:
                winreg.DeleteValue(key, APP_NAME)
            except FileNotFoundError:
                pass


DEBUG_ARTIFACTS_KEEP = 5
DEBUG_PREFIXES = ("hotline-verification", "hotline-no-offers", "ekatalog-no-offers")


def prune_debug_artifacts(prefix: str) -> None:
    """Keep only the newest few debug pages per kind (names sort by time)."""
    for suffix in ("html", "png"):
        for path in sorted(APP_DIR.glob(f"debug-{prefix}-*.{suffix}"))[:-DEBUG_ARTIFACTS_KEEP]:
            with contextlib.suppress(OSError):
                path.unlink()


def save_debug_artifacts(page, prefix: str) -> tuple[Optional[Path], Optional[Path]]:
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    html_path: Optional[Path] = APP_DIR / f"debug-{prefix}-{stamp}.html"
    png_path: Optional[Path] = APP_DIR / f"debug-{prefix}-{stamp}.png"
    try:
        html_path.write_text(page.content(), encoding="utf-8")
    except Exception as e:
        log(f"Could not save debug HTML: {e}")
        html_path = None
    try:
        page.screenshot(path=str(png_path), full_page=True, timeout=15000)
    except Exception as e:
        log(f"Could not save debug screenshot: {e}")
        png_path = None
    prune_debug_artifacts(prefix)
    return html_path, png_path


def maybe_save_debug_artifacts(settings: dict, page, prefix: str) -> tuple[Optional[Path], Optional[Path]]:
    if not bool(settings.get("save_debug_html_on_error", True)):
        return None, None
    return save_debug_artifacts(page, prefix)


def _context_kwargs() -> dict:
    kwargs = {
        "viewport": {"width": 1440, "height": 1100},
        "locale": "uk-UA",
        "timezone_id": "Europe/Kyiv",
        "extra_http_headers": {
            "Accept-Language": "uk-UA,uk;q=0.9,en-US;q=0.8,en;q=0.7",
            "DNT": "1",
        },
    }
    if BROWSER_STATE_FILE.exists():
        try:
            data = json.loads(BROWSER_STATE_FILE.read_text(encoding="utf-8"))
            if isinstance(data, dict) and isinstance(data.get("cookies", []), list):
                kwargs["storage_state"] = str(BROWSER_STATE_FILE)
        except Exception as e:
            log(f"Ignoring invalid browser storage state: {e}")
    return kwargs


def install_stealth(context) -> None:
    context.add_init_script(
        r"""
        (() => {
          try { Object.defineProperty(navigator, 'webdriver', {get: () => undefined}); } catch(e) {}
          try { Object.defineProperty(navigator, 'languages', {get: () => ['uk-UA','uk','en-US','en']}); } catch(e) {}
          try { Object.defineProperty(navigator, 'platform', {get: () => 'Win32'}); } catch(e) {}
          try { window.chrome = window.chrome || {runtime:{}}; } catch(e) {}
        })();
        """
    )


# One check cycle shares a single Playwright driver and browser across all sources
# (each source still gets its own fresh context).  Launching Edge once instead of
# once per source cuts CPU time and peak memory substantially on slow PCs.
_BROWSER_CYCLE = threading.local()

# Light mode (default): no images/fonts/media, one renderer process, no GPU process,
# and no third-party scripts or ad/tracker frames.  Measured on 4 sources it cut
# browser CPU ~50% and peak private memory ~35% with identical results.  If a source
# fails in light mode, its retry runs with full page loading (see _fetch_target_offers).
LIGHT_MODE_ARGS = [
    "--blink-settings=imagesEnabled=false", "--disable-extensions", "--disable-background-networking",
    "--disable-component-update", "--disable-default-apps", "--disable-sync", "--no-first-run",
    "--mute-audio", "--disable-gpu", "--disable-site-isolation-trials", "--renderer-process-limit=2",
    "--disable-features=IsolateOrigins,site-per-process,Translate,MediaRouter,OptimizationHints",
]
_FIRST_PARTY_RE = re.compile(r"^https?://([a-z0-9-]+\.)*(hotline\.ua|ek\.ua|e-katalog\.ua|ekatalog\.ua)(:\d+)?(/|$)", re.I)


def _light_route(route) -> None:
    try:
        req = route.request
        rtype = req.resource_type
        first_party = bool(_FIRST_PARTY_RE.match(req.url))
        in_subframe = False
        try:
            in_subframe = req.frame.parent_frame is not None
        except Exception:
            pass
        if rtype in ("image", "media", "font") or (not first_party and (rtype in ("script", "ping", "websocket", "eventsource") or in_subframe)):
            route.abort()
            return
    except Exception:
        pass
    try:
        route.continue_()
    except Exception:
        pass


class _SharedBrowser:
    """Browser proxy handed to a fetcher inside a cycle: its close() is a no-op."""

    def __init__(self, browser):
        self._browser = browser

    def __getattr__(self, name):
        return getattr(self._browser, name)

    def close(self):
        pass


@contextlib.contextmanager
def browser_cycle():
    """Share one Playwright driver + browser across every source of one check."""
    if getattr(_BROWSER_CYCLE, "active", False):
        yield
        return
    _BROWSER_CYCLE.active, _BROWSER_CYCLE.playwright, _BROWSER_CYCLE.browser, _BROWSER_CYCLE.key = True, None, None, None
    try:
        yield
    finally:
        browser, pw = _BROWSER_CYCLE.browser, _BROWSER_CYCLE.playwright
        _BROWSER_CYCLE.active, _BROWSER_CYCLE.playwright, _BROWSER_CYCLE.browser, _BROWSER_CYCLE.key = False, None, None, None
        for closer in ((browser.close if browser is not None else None), (pw.stop if pw is not None else None)):
            if closer is not None:
                try:
                    closer()
                except Exception:
                    pass


@contextlib.contextmanager
def _playwright_session():
    if getattr(_BROWSER_CYCLE, "active", False):
        if _BROWSER_CYCLE.playwright is None:
            _BROWSER_CYCLE.playwright = sync_playwright().start()
        yield _BROWSER_CYCLE.playwright
    else:
        with sync_playwright() as p:
            yield p


def launch_headless_context(playwright, settings: dict):
    channel = str(settings.get("browser_channel", "msedge") or "msedge")
    headless = bool(settings.get("browser_headless", True))
    light = bool(settings.get("browser_light_mode", True))
    timeout_ms = max(15000, min(int(float(settings.get("browser_navigation_timeout_seconds", 45) or 45) * 1000), 180000))
    args = ["--disable-blink-features=AutomationControlled", "--window-size=1440,1100", "--lang=uk-UA"]
    if light:
        args += LIGHT_MODE_ARGS
    shared = bool(getattr(_BROWSER_CYCLE, "active", False)) and getattr(_BROWSER_CYCLE, "playwright", None) is playwright
    key = (channel, headless, light)
    browser = None
    if shared and _BROWSER_CYCLE.browser is not None and _BROWSER_CYCLE.key == key:
        try:
            if _BROWSER_CYCLE.browser.is_connected():
                browser = _BROWSER_CYCLE.browser
        except Exception:
            browser = None
    if browser is None:
        if shared and _BROWSER_CYCLE.browser is not None:
            try: _BROWSER_CYCLE.browser.close()
            except Exception: pass
            _BROWSER_CYCLE.browser = None
        try:
            browser = playwright.chromium.launch(channel=channel, headless=headless, args=args)
        except Exception as first_error:
            browser_name = {"msedge": "Edge", "chrome": "Chrome"}.get(channel, channel)
            log(f"{browser_name} launch attempt 1 failed; retrying defaults: {type(first_error).__name__}: {trim(str(first_error), 350)}")
            time.sleep(0.8)
            browser = playwright.chromium.launch(channel=channel, headless=headless)
        if shared:
            _BROWSER_CYCLE.browser, _BROWSER_CYCLE.key = browser, key
    try:
        context = browser.new_context(**_context_kwargs())
        context.set_default_timeout(timeout_ms)
        context.set_default_navigation_timeout(timeout_ms)
    except Exception:
        if not shared:
            browser.close()
        raise
    install_stealth(context)
    if light:
        context.route("**/*", _light_route)
    return (_SharedBrowser(browser) if shared else browser), context


def _save_browser_state(context, prefix: str) -> None:
    try:
        context.storage_state(path=str(BROWSER_STATE_FILE))
    except Exception as e:
        log(f"{prefix} storage state warning: {trim(str(e), 300)}")


# ---------------------------- Hotline ---------------------------------

def is_hotline_challenge(text: str) -> bool:
    t = (text or "").lower()
    return any(x in t for x in (
        "автоматична перевірка проти небажаних ботів",
        "automatic checking against unwanted bots",
        "verify you are human",
        "checking your browser",
    ))


def wait_for_hotline_challenge(page, timeout_seconds: float, cancel_event: Optional[threading.Event] = None) -> bool:
    deadline = time.monotonic() + max(1.0, timeout_seconds)
    first_seen = None
    while time.monotonic() < deadline:
        raise_if_check_cancelled(cancel_event)
        try:
            text = page.locator("body").inner_text(timeout=5000)
        except Exception:
            text = ""
        if not is_hotline_challenge(text):
            if first_seen is not None:
                log(f"Hotline verification cleared after {time.monotonic() - first_seen:.1f}s")
            return True
        if first_seen is None:
            first_seen = time.monotonic()
            log(f"Hotline verification detected; waiting up to {timeout_seconds:.0f}s")
        page.wait_for_timeout(500)
        raise_if_check_cancelled(cancel_event)
    return False


def _hotline_header_range(page) -> Optional[tuple[int, int]]:
    try:
        text = page.locator("body").inner_text(timeout=5000)
    except Exception:
        return None
    m = re.search(r"ціни\s*:\s*([\d\s\u00a0\u202f]+)\s*[–—-]\s*([\d\s\u00a0\u202f]+)\s*₴", text, re.I)
    if not m:
        return None
    try:
        lo = int(re.sub(r"\D", "", m.group(1)))
        hi = int(re.sub(r"\D", "", m.group(2)))
        return (lo, hi) if 0 < lo <= hi <= 100000000 else None
    except Exception:
        return None


def _hotline_nuxt_offers(page) -> tuple[list[Offer], dict]:
    try:
        payload = page.evaluate(
            r"""
            () => {
              try {
                const p = window.__NUXT__ && window.__NUXT__.state && window.__NUXT__.state.product;
                const edges = p && p.offers && Array.isArray(p.offers.edges) ? p.offers.edges : null;
                if (!p || !edges) return null;
                return {
                  rows: edges.map(edge => {
                    const n = edge && edge.node ? edge.node : null;
                    if (!n || n.visible === false) return null;
                    return {
                      shop: String(n.firmTitle || ''),
                      price: Number(n.price),
                      url: String(n.conversionUrl || (n._id ? ('/go/price/' + n._id + '/') : '')),
                      rank: n.sortPlace && n.sortPlace.price_asc != null ? Number(n.sortPlace.price_asc) : null,
                    };
                  }).filter(Boolean),
                  offer_count: Number(p.offerCount || p.quantity || 0),
                  min_price: Number(p.minPrice || 0),
                  max_price: Number(p.maxPrice || 0),
                };
              } catch (e) { return {error:String(e), rows:[]}; }
            }
            """
        )
    except Exception as e:
        log(f"Hotline Nuxt evaluate warning: {type(e).__name__}: {trim(str(e), 300)}")
        return [], {}
    if not isinstance(payload, dict):
        return [], {}
    merged: dict[str, Offer] = {}
    for row in payload.get("rows", []) if isinstance(payload.get("rows"), list) else []:
        if not isinstance(row, dict):
            continue
        shop = trim(str(row.get("shop") or ""), 100)
        try:
            price = int(round(float(row.get("price"))))
        except Exception:
            continue
        if not shop or not 0 < price <= 100000000:
            continue
        raw_url = str(row.get("url") or "").strip()
        url = normalize_url(urllib.parse.urljoin("https://hotline.ua/", raw_url)) if raw_url else ""
        offer = Offer(shop=shop, price=price, url=url, source="hotline")
        prev = merged.get(offer.shop_key)
        if prev is None or offer.price < prev.price:
            merged[offer.shop_key] = offer
    offers = sorted(merged.values(), key=lambda o: (o.price, o.shop.lower()))
    log(
        "Hotline Nuxt: rows=%s valid=%s declared=%s min=%s max=%s"
        % (len(payload.get("rows", [])), len(offers), payload.get("offer_count"), payload.get("min_price"), payload.get("max_price"))
    )
    return offers, payload


def _hotline_strict_dom_fallback(page) -> list[Offer]:
    """Currency + BUY anchored fallback only; never accepts specs like 2048/2400."""
    try:
        rows = page.evaluate(
            r"""
            () => {
              const clean=s=>(s||'').replace(/\u00a0|\u202f/g,' ').replace(/\s+/g,' ').trim();
              const money=/((?:\d{1,3}[\s.,])+\d{3}|\d{4,6})\s*(?:₴|грн)/i;
              const out=[];
              for (const buy of [...document.querySelectorAll('a,button,[role="button"]')]) {
                if (!/^(купити|в магазин|до магазину|замовити)$/i.test(clean(buy.textContent))) continue;
                let cur=buy.parentElement, card=null;
                for(let i=0;i<10 && cur && cur!==document.body;i++,cur=cur.parentElement){
                  const txt=clean(cur.textContent); if(txt.length>3000) continue;
                  if(money.test(txt)){ card=cur; break; }
                }
                if(!card) continue;
                const txt=clean(card.textContent); const m=txt.match(money); if(!m) continue;
                let shop='';
                for(const a of [...card.querySelectorAll('a[href]')]){
                  if(a===buy) continue;
                  const t=clean(a.textContent || (a.querySelector('img[alt]')||{}).alt || '');
                  if(t && t.length<80 && !/ecoflow|delta|купити|гарант|відгук|поскарж/i.test(t)){shop=t;break;}
                }
                out.push({shop, price:m[1], url:buy.href||''});
              }
              return out;
            }
            """
        )
    except Exception:
        return []
    merged: dict[str, Offer] = {}
    for row in rows if isinstance(rows, list) else []:
        shop = trim(str(row.get("shop") or ""), 100)
        try:
            price = int(re.sub(r"\D", "", str(row.get("price") or "")))
        except Exception:
            continue
        if not shop or not 0 < price <= 100000000:
            continue
        o = Offer(shop=shop, price=price, url=normalize_url(str(row.get("url") or "")), source="hotline")
        if o.shop_key not in merged or o.price < merged[o.shop_key].price:
            merged[o.shop_key] = o
    return sorted(merged.values(), key=lambda o: (o.price, o.shop.lower()))


def _hotline_list_complete(offers: list[Offer], meta: dict, top_n: int) -> bool:
    """True when the seller list in the page is final: it holds the cheapest price the page
    itself declares, and either enough shops or every declared offer."""
    try:
        low = int(round(float(meta.get("min_price") or 0)))
        declared = int(meta.get("offer_count") or 0)
        rows = len(meta.get("rows") or [])
    except (TypeError, ValueError):
        return False
    if not offers or low <= 0 or offers[0].price != low:
        return False
    return len(offers) >= top_n or 0 < declared <= rows


def _hotline_ready_offers(page, top_n: int, timeout_seconds: float, cancel_event: Optional[threading.Event] = None) -> Optional[tuple[list[Offer], dict]]:
    """Read the sellers as soon as the page has them. None: not a normal product page, use the patient path."""
    deadline = time.monotonic() + timeout_seconds
    loaded_at: Optional[float] = None
    while time.monotonic() < deadline:
        raise_if_check_cancelled(cancel_event)
        try:
            state, has_list = page.evaluate(
                "() => { const s = window.__NUXT__ && window.__NUXT__.state, p = s && s.product;"
                " return [document.readyState, !!(p && p.offers && Array.isArray(p.offers.edges) && p.offers.edges.length)]; }"
            )
        except Exception:
            state, has_list = "loading", False  # the document is being replaced
        if has_list:
            offers, meta = _hotline_nuxt_offers(page)
            if _hotline_list_complete(offers, meta, top_n):
                return offers, meta
        if state != "loading":
            loaded_at = loaded_at if loaded_at is not None else time.monotonic()
            if time.monotonic() - loaded_at > 1.0:
                return None
        page.wait_for_timeout(250 if has_list else 50)
    return None


def fetch_hotline_offers(settings: dict, url: str, cancel_event: Optional[threading.Event] = None) -> list[Offer]:
    url = str(url or "").strip()
    channel = str(settings.get("browser_channel", "msedge"))
    top_n = max(1, min(20, int(settings.get("top_n", 5))))
    challenge_wait = max(5.0, min(float(settings.get("challenge_wait_seconds", 35)), 90.0))
    raise_if_check_cancelled(cancel_event)
    log(f"Hotline: launching {channel}, headless=True, parser=Nuxt seller graph")
    with _playwright_session() as p:
        browser = context = None
        browser, context = launch_headless_context(p, settings)
        try:
            page = context.new_page()
            resp = page.goto(url, wait_until="commit", timeout=60000)
            raise_if_check_cancelled(cancel_event)
            log(f"Hotline navigation: HTTP={resp.status if resp else 'n/a'}, url={page.url}")
            ready = _hotline_ready_offers(page, top_n, 60.0, cancel_event)
            if ready is None:
                # A bot check, or a page whose list does not match its own summary: let it finish loading.
                page.wait_for_load_state("domcontentloaded", timeout=60000)
                if not wait_for_hotline_challenge(page, challenge_wait, cancel_event):
                    html, png = maybe_save_debug_artifacts(settings, page, "hotline-verification")
                    detail = f"; debug={html}/{png}" if html or png else ""
                    raise RuntimeError(tr_app(f"Hotline's bot check did not finish in {challenge_wait:.0f} s", f"Перевірка Hotline на бота не завершилась за {challenge_wait:.0f} с") + detail)
                try:
                    page.wait_for_load_state("networkidle", timeout=12000)
                except PlaywrightTimeoutError:
                    pass
                raise_if_check_cancelled(cancel_event)
                page.wait_for_timeout(600)
            raise_if_check_cancelled(cancel_event)
            range_hint = _hotline_header_range(page)
            if range_hint:
                log(f"Hotline header range: {range_hint[0]}..{range_hint[1]} UAH")
            offers, meta = ready if ready is not None else _hotline_nuxt_offers(page)
            if range_hint:
                offers = [o for o in offers if range_hint[0] <= o.price <= range_hint[1]]
            if len(offers) < top_n:
                log(f"Hotline Nuxt has only {len(offers)} offers; strict DOM fallback")
                fallback = _hotline_strict_dom_fallback(page)
                by_shop = {o.shop_key: o for o in offers}
                for o in fallback:
                    if range_hint and not (range_hint[0] <= o.price <= range_hint[1]):
                        continue
                    if o.shop_key not in by_shop or o.price < by_shop[o.shop_key].price:
                        by_shop[o.shop_key] = o
                offers = sorted(by_shop.values(), key=lambda o: (o.price, o.shop.lower()))
            raise_if_check_cancelled(cancel_event)
            offers = offers[:top_n]
            if not offers:
                html, png = maybe_save_debug_artifacts(settings, page, "hotline-no-offers")
                detail = f"; debug={html}/{png}" if html or png else ""
                raise RuntimeError(tr_app("Hotline opened, but no offers were found", "Hotline відкрився, але пропозиції не знайдені") + detail)
            return offers
        finally:
            if context is not None:
                _save_browser_state(context, "Hotline")
                try: context.close()
                except Exception: pass
            if browser is not None:
                try: browser.close()
                except Exception: pass


# ---------------------------- E-Katalog -------------------------------

def _ekatalog_price_from_currency_text(value: str) -> Optional[int]:
    """Exact currency-safety principle from ecoflow_price_updater v5.5.9."""
    match = re.search(
        r"(?<!\d)(\d[\d\s\u00a0\u202f]*)(?:[,.]\d{1,2})?\s*(?:грн\.?|₴|uah)(?=$|[^\w])",
        value or "",
        flags=re.I,
    )
    if not match:
        return None
    try:
        price = int(re.sub(r"\D", "", match.group(1)))
    except Exception:
        return None
    return price if 0 < price <= 100000000 else None


def _norm_variant(value: str) -> str:
    value = (value or "").lower().replace("×", "x").replace("–", "-").replace("—", "-")
    value = re.sub(r"[^a-zа-яіїєґ0-9]+", " ", value, flags=re.I)
    return re.sub(r"\s+", " ", value).strip()


_EKATALOG_PRODUCT_PATH_RE = re.compile(r"^(/(?:ua/)?)([A-Za-z0-9_-]+)\.html?$", re.I)


def _ekatalog_price_list_url(url: str) -> str:
    """Price-list page of a product link (/ua/NAME.htm -> /ua/prices/name/), "" for any other link.

    The product page lists shops in the site's own order, a few at a time; the price list can be sorted by price.
    """
    try:
        parts = urlsplit(str(url or ""))
    except ValueError:
        return ""
    m = _EKATALOG_PRODUCT_PATH_RE.match(parts.path)
    if not m or parts.query:
        return ""
    return urlunsplit((parts.scheme, parts.netloc, f"{m.group(1)}prices/{m.group(2).lower()}/", "", ""))


def _ekatalog_wait_rows(page, deadline: float, cancel_event: Optional[threading.Event] = None) -> int:
    while True:
        raise_if_check_cancelled(cancel_event)
        rows = _ekatalog_dom_row_count(page)
        if rows > 0 or time.monotonic() >= deadline:
            return rows
        page.wait_for_timeout(60)


def _ekatalog_open(page, url: str, model_deadline: float, wait_page: float, cancel_event: Optional[threading.Event] = None):
    """Open the sortable price list of a product link when it exists, otherwise the link itself."""
    list_url = _ekatalog_price_list_url(url)
    if list_url:
        try:
            resp = page.goto(list_url, wait_until="domcontentloaded", timeout=30000)
            # A redirect elsewhere would be another product or a category: never read prices from it.
            same_page = urlsplit(page.url).path.rstrip("/").lower() == urlsplit(list_url).path.rstrip("/").lower()
            if resp is not None and resp.status < 400 and same_page and _ekatalog_wait_rows(page, min(model_deadline, time.monotonic() + 3.0), cancel_event) > 0:
                return resp
            log(f"E-Katalog: no price list at {list_url}; reading the product page")
        except CheckCancelled:
            raise
        except Exception as e:
            log(f"E-Katalog price list warning: {type(e).__name__}: {trim(str(e), 200)}")
    resp = page.goto(url, wait_until="domcontentloaded", timeout=60000)
    _ekatalog_wait_rows(page, min(model_deadline, time.monotonic() + wait_page), cancel_event)
    return resp


def _ekatalog_sort_by_price(page, model_deadline: float, load_wait: float, cancel_event: Optional[threading.Event] = None) -> tuple[str, bool]:
    """Ask for cheapest-first order. Returns (action, sorted): sorted only once the list was really replaced."""
    action = "missing"
    for wait in (1.5, load_wait):  # the first click can come before the page's own script is ready
        try:
            page.evaluate("() => document.querySelectorAll('table.where-buy-table tr').forEach(r => r.setAttribute('data-pm-old', '1'))")
        except Exception:
            pass
        action = _ekatalog_click_price_sort(page)
        if action != "clicked":
            return action, action == "already"
        deadline = min(model_deadline, time.monotonic() + wait)
        while time.monotonic() < deadline:
            raise_if_check_cancelled(cancel_event)
            try:
                rows, old = page.evaluate(
                    "() => { const q = 'table.where-buy-table tr[class*=\"shop-\"]';"
                    " return [document.querySelectorAll(q).length, document.querySelectorAll(q + '[data-pm-old]').length]; }"
                )
            except Exception:
                rows, old = 0, 0  # the click can also be a normal navigation
            if rows > 0 and old == 0:
                return action, True
            page.wait_for_timeout(60)
    return action, False


def _ekatalog_rows_ascending(rows: list[dict]) -> bool:
    prices = [v for v in (_ekatalog_price_from_currency_text(str(r.get("priceText") or "")) for r in rows if isinstance(r, dict)) if v is not None]
    return bool(prices) and prices == sorted(prices)


def _ekatalog_dom_row_count(page) -> int:
    try:
        return int(page.evaluate("() => document.querySelectorAll('table.where-buy-table tr[class*=\\\"shop-\\\"]').length") or 0)
    except Exception:
        return 0


def _ekatalog_click_price_sort(page) -> str:
    try:
        return str(page.evaluate(
            r"""
            () => {
              const links = [...document.querySelectorAll('a')];
              for (const a of links) {
                const text = (a.innerText || a.textContent || '').trim().toLowerCase();
                if (!/за ціною|по цене|by price/.test(text)) continue;
                const src = String(a.getAttribute('jsource') || a.getAttribute('href') || '');
                if (src.includes('order_=price_desc')) return 'already';
                if (src.includes('order_=price')) {
                  a.scrollIntoView({block:'center'});
                  a.click();
                  return 'clicked';
                }
              }
              return 'missing';
            }
            """
        ) or "")
    except Exception as e:
        log(f"E-Katalog sort warning: {type(e).__name__}: {trim(str(e), 300)}")
        return "error"


def _ekatalog_click_more(page) -> bool:
    try:
        return bool(page.evaluate(
            r"""
            () => {
              const visible = el => {
                if (!el) return false;
                let cur = el;
                while (cur && cur.nodeType === 1) {
                  const st = getComputedStyle(cur);
                  if (st.display === 'none' || st.visibility === 'hidden' || st.opacity === '0') return false;
                  cur = cur.parentElement;
                }
                return true;
              };
              const nodes = [...document.querySelectorAll('.list-more-div, .list-more [jtype="click"], [jsource*="mui_item_wherebuy.php"]')];
              for (const node of nodes) {
                if (!visible(node)) continue;
                const text = (node.innerText || node.textContent || '').trim().toLowerCase();
                const src = String(node.getAttribute('jsource') || '');
                if (src.includes('p_start_=') && (/пропози|предлож|more/.test(text) || node.classList.contains('list-more-div'))) {
                  node.scrollIntoView({block:'center'});
                  node.click();
                  return true;
                }
              }
              return false;
            }
            """
        ))
    except Exception as e:
        log(f"E-Katalog load-more warning: {type(e).__name__}: {trim(str(e), 300)}")
        return False


def _ekatalog_declared_offer_count(page) -> Optional[int]:
    try:
        text = page.locator("body").inner_text(timeout=5000).replace("\u00a0", " ")
    except Exception:
        return None
    for pattern in (
        r"Де\s*купити\D{0,30}(\d{1,4})",
        r"Усі\s*ціни\D{0,30}(\d{1,4})",
        r"Порівняти\s*ціни\D{0,30}(\d{1,4})",
    ):
        m = re.search(pattern, text, re.I)
        if m:
            try: return int(m.group(1))
            except Exception: pass
    return None


def _ekatalog_dom_rows(page) -> list[dict]:
    try:
        rows = page.evaluate(
            r"""
            () => [...document.querySelectorAll('table.where-buy-table tr')].map(row => {
              const shopClass = [...row.classList].find(v => v.startsWith('shop-')) || '';
              const priceCell = row.querySelector('td.where-buy-price');
              if (!priceCell) return null;
              const priceLink = priceCell.querySelector('a');
              const desc = row.querySelector('td.where-buy-description');
              const titleNode = desc ? desc.querySelector('h3') : null;
              const shopNode = desc ? desc.querySelector('.it-shop') : null;
              let shop = shopNode ? (shopNode.innerText || shopNode.textContent || '').trim() : '';
              if (!shop && desc) {
                const seller = [...desc.querySelectorAll('a')].find(a => {
                  const t=(a.innerText || a.textContent || '').trim();
                  return t && t.length < 90 && !/перейти|купити|в магазин|детальніше/i.test(t);
                });
                if (seller) shop=(seller.innerText || seller.textContent || '').trim();
              }
              return {
                shopClass,
                shop,
                title: titleNode ? (titleNode.innerText || titleNode.textContent || '').trim() : (desc ? (desc.innerText || desc.textContent || '').trim() : ''),
                priceText: priceLink ? (priceLink.innerText || priceLink.textContent || '').trim() : (priceCell.innerText || priceCell.textContent || '').trim(),
                url: priceLink && priceLink.href ? priceLink.href : ''
              };
            }).filter(Boolean)
            """
        )
        return rows if isinstance(rows, list) else []
    except Exception as e:
        log(f"E-Katalog row extraction warning: {type(e).__name__}: {trim(str(e), 300)}")
        return []


def _ekatalog_rows_to_offers(rows: list[dict]) -> tuple[list[Offer], int, int]:
    """Equivalent validation to v5.5.9 _merge_ekatalog_rows for this one model."""
    scanned = 0
    rejected = 0
    by_shop: dict[str, Offer] = {}
    seen: set[tuple[str, str, int]] = set()
    for row in rows:
        if not isinstance(row, dict):
            continue
        scanned += 1
        price = _ekatalog_price_from_currency_text(str(row.get("priceText") or ""))
        if price is None:
            rejected += 1
            continue
        title = trim(str(row.get("title") or ""), 600)
        shop = trim(str(row.get("shop") or ""), 100)
        if not shop:
            rejected += 1
            continue
        key = (shop.lower(), _norm_variant(title), price)
        if key in seen:
            continue
        seen.add(key)
        o = Offer(shop=shop, price=price, url=normalize_url(str(row.get("url") or "")), source="ekatalog")
        if o.shop_key not in by_shop or o.price < by_shop[o.shop_key].price:
            by_shop[o.shop_key] = o
    return sorted(by_shop.values(), key=lambda o: (o.price, o.shop.lower())), scanned, rejected


def fetch_ekatalog_offers(settings: dict, url: str, cancel_event: Optional[threading.Event] = None) -> list[Offer]:
    """Generic browser-first E-Katalog collector, ported from ecoflow_price_updater v5.5.9."""
    url = str(url or "").strip()
    channel = str(settings.get("browser_channel", "msedge"))
    top_n = max(1, min(20, int(settings.get("top_n", 5))))
    wait_page = max(2.0, float(settings.get("ekatalog_browser_wait_seconds", 8.0)))
    load_wait = max(1.5, float(settings.get("ekatalog_browser_load_more_wait_seconds", 7.0)))
    max_clicks = max(1, int(settings.get("ekatalog_browser_max_load_more_clicks", 12)))
    model_timeout = max(10.0, min(180.0, float(settings.get("ekatalog_browser_model_timeout_seconds", 55.0))))
    model_deadline = time.monotonic() + model_timeout

    raise_if_check_cancelled(cancel_event)
    log(f"E-Katalog: launching {channel}, headless=True, mechanism=v5.5.9 where-buy/load-more")
    with _playwright_session() as p:
        browser = context = None
        browser, context = launch_headless_context(p, settings)
        try:
            page = context.new_page()
            resp = _ekatalog_open(page, url, model_deadline, wait_page, cancel_event)
            raise_if_check_cancelled(cancel_event)
            log(f"E-Katalog navigation: HTTP={resp.status if resp else 'n/a'}, url={page.url}")
            try: title = page.title()
            except Exception: title = ""
            try: body = page.locator("body").inner_text(timeout=5000)[:16000]
            except Exception: body = ""
            identity = re.sub(r"\s+", " ", f"{title} {body}".lower())
            if not identity.strip():
                raise RuntimeError(tr_app("E-Katalog returned an empty page", "E-Katalog відкрив порожню сторінку"))
            log(f"E-Katalog page title: {trim(title, 160)}")

            declared = _ekatalog_declared_offer_count(page)
            before_sort = _ekatalog_dom_row_count(page)
            sort_action, sorted_list = _ekatalog_sort_by_price(page, model_deadline, load_wait, cancel_event)
            log(f"E-Katalog: sort={sort_action}, applied={sorted_list}; rows={before_sort}->{_ekatalog_dom_row_count(page)}; declared={declared or '?'}; url={page.url}")

            all_rows: dict[tuple[str, str, str, str], dict] = {}

            def merge_live() -> tuple[int, int, int]:
                for row in _ekatalog_dom_rows(page):
                    key = (
                        str(row.get("shopClass") or row.get("shop") or ""),
                        str(row.get("title") or ""),
                        str(row.get("priceText") or ""),
                        str(row.get("url") or ""),
                    )
                    all_rows[key] = row
                offers_now, scanned_now, rejected_now = _ekatalog_rows_to_offers(list(all_rows.values()))
                return len(offers_now), scanned_now, rejected_now

            valid, scanned, rejected = merge_live()
            log(f"E-Katalog: initial scanned={scanned}, valid_shops={valid}, rejected={rejected}")

            clicks = 0
            while clicks < max_clicks and time.monotonic() < model_deadline:
                raise_if_check_cancelled(cancel_event)
                if declared is not None and scanned >= declared:
                    break
                if sorted_list and valid >= top_n and _ekatalog_rows_ascending(_ekatalog_dom_rows(page)):
                    break  # cheapest first: every shop still to load costs at least as much
                prev_dom = _ekatalog_dom_row_count(page)
                prev_scanned = scanned
                if not _ekatalog_click_more(page):
                    break
                clicks += 1
                growth_deadline = min(model_deadline, time.monotonic() + load_wait)
                while time.monotonic() < growth_deadline:
                    raise_if_check_cancelled(cancel_event)
                    page.wait_for_timeout(60)
                    if _ekatalog_dom_row_count(page) > prev_dom:
                        break
                valid, scanned, rejected = merge_live()
                log(f"E-Katalog: load-more #{clicks} -> scanned={scanned}/{declared or '?'}, valid={valid}")
                if scanned <= prev_scanned:
                    break

            raise_if_check_cancelled(cancel_event)
            offers, scanned, rejected = _ekatalog_rows_to_offers(list(all_rows.values()))
            offers = offers[:top_n]
            log(f"E-Katalog extractor: TOP={len(offers)}, scanned={scanned}, rejected={rejected}, clicks={clicks}")
            if not offers:
                html, png = maybe_save_debug_artifacts(settings, page, "ekatalog-no-offers")
                detail = f"; debug={html}/{png}" if html or png else ""
                raise RuntimeError(tr_app("E-Katalog opened, but no shops or prices were found", "E-Katalog відкрився, але магазини й ціни не знайдені") + detail)
            return offers
        finally:
            if context is not None:
                _save_browser_state(context, "E-Katalog")
                try: context.close()
                except Exception: pass
            if browser is not None:
                try: browser.close()
                except Exception: pass


# ---------------------- aggregation / messages ------------------------

def combine_offers(results: dict[str, list[Offer]], top_n: int) -> list[Offer]:
    by_shop: dict[str, Offer] = {}
    for offers in results.values():
        for o in offers:
            prev = by_shop.get(o.shop_key)
            if prev is None or o.price < prev.price:
                by_shop[o.shop_key] = o
    return sorted(by_shop.values(), key=lambda o: (o.price, o.shop.lower(), o.source))[:top_n]


def tg_escape(value: object) -> str:
    """Escape dynamic text for Telegram HTML parse mode."""
    return html.escape(str(value), quote=False)


def tg_escape_url(value: object) -> str:
    """Escape a URL so it is also safe inside href="…" in a custom template."""
    return html.escape(str(value), quote=True)


def tg_bold(value: object) -> str:
    return f"<b>{tg_escape(value)}</b>"


def tg_link(label: object, url: str) -> str:
    """Compact clickable Telegram seller label."""
    text = tg_escape(label)
    if not url:
        return text
    safe_url = html.escape(str(url), quote=True)
    return f'<a href="{safe_url}">{text}</a>'


def tg_price(price: int) -> str:
    return tg_bold(fmt_price(price))


def tg_plain(value: str) -> str:
    """Remove Telegram HTML markup for Windows toast/local UI text."""
    return html.unescape(re.sub(r"<[^>]+>", "", value or ""))


def tg_limit(message: str, limit: int = 4000) -> str:
    """Preview-only limiter kept for compact in-app samples.

    Real Telegram delivery is never truncated; :func:`telegram_split_html`
    splits long messages into multiple valid HTML messages instead.
    """
    if len(message) <= limit:
        return message
    lines: list[str] = []
    used = 0
    for line in message.splitlines():
        extra = len(line) + (1 if lines else 0)
        if used + extra > limit - 2:
            break
        lines.append(line)
        used += extra
    return "\n".join(lines).rstrip() + "\n…"


_TG_OPEN_TAG_RE = re.compile(r"^<\s*([A-Za-z0-9]+)(?:\s[^>]*)?>$")
_TG_CLOSE_TAG_RE = re.compile(r"^<\s*/\s*([A-Za-z0-9]+)\s*>$")
_TG_SELF_CLOSING_RE = re.compile(r"^<\s*(?:br|hr)\b[^>]*?/?>$", re.I)
_TG_TOKEN_RE = re.compile(r"(<[^>]+>)", re.S)
_TG_SPLITTABLE_TAGS = {"b", "strong", "i", "em", "u", "ins", "s", "strike", "del", "code", "pre", "a", "span", "tg-spoiler", "blockquote"}


def _tg_closing_suffix(stack: list[tuple[str, str]]) -> str:
    return "".join(f"</{name}>" for name, _open in reversed(stack))


def _tg_reopen_prefix(stack: list[tuple[str, str]]) -> str:
    return "".join(open_tag for _name, open_tag in stack)


def _tg_text_units(text: str) -> list[str]:
    """Split plain text at natural boundaries without splitting HTML entities."""
    if not text:
        return []
    # Prefer full lines. A pathological single long line is split further below.
    lines = text.splitlines(keepends=True)
    return lines or [text]


def _tg_small_text_units(text: str) -> list[str]:
    """Word/entity-aware fallback for a line that alone exceeds the chunk size."""
    # Entities are kept atomic; normal words keep their following spaces.
    entity_or_char = re.compile(r"&(?:#\d+|#x[0-9A-Fa-f]+|[A-Za-z][A-Za-z0-9]+);|.", re.S)
    atoms = entity_or_char.findall(text)
    out: list[str] = []
    buf = ""
    for atom in atoms:
        buf += atom
        if atom.isspace():
            out.append(buf)
            buf = ""
    if buf:
        out.append(buf)
    return out


def telegram_split_html(message: str, limit: int = 3600) -> list[str]:
    """Split Telegram HTML into multiple valid messages without truncation.

    Telegram caps one text message at 4096 characters. We intentionally keep a
    safety margin because Telegram counts text after entity parsing, while the
    source string also contains HTML markup. Splits prefer existing line
    boundaries. If formatting spans a split, tags are closed at the end of the
    current part and reopened in the next part.
    """
    message = str(message or "")
    if not message:
        return []
    if len(message) <= limit:
        return [message]

    chunks: list[str] = []
    stack: list[tuple[str, str]] = []
    current = ""

    def has_visible_text(value: str) -> bool:
        return bool(html.unescape(re.sub(r"<[^>]+>", "", value)).strip())

    def flush() -> None:
        nonlocal current
        suffix = _tg_closing_suffix(stack)
        candidate = current + suffix
        if has_visible_text(candidate):
            chunks.append(candidate.rstrip())
        current = _tg_reopen_prefix(stack)

    def ensure_room(piece: str, projected_stack: Optional[list[tuple[str, str]]] = None) -> None:
        nonlocal current
        st = stack if projected_stack is None else projected_stack
        suffix = _tg_closing_suffix(st)
        if len(current) + len(piece) + len(suffix) <= limit:
            return
        # Never emit a chunk that consists only of reopened formatting tags.
        if has_visible_text(current):
            flush()

    def append_text_piece(piece: str) -> None:
        nonlocal current
        if not piece:
            return
        ensure_room(piece)
        suffix = _tg_closing_suffix(stack)
        if len(current) + len(piece) + len(suffix) <= limit:
            current += piece
            return
        # A single line/word is still too large. Split it atomically.
        units = _tg_small_text_units(piece)
        if len(units) == 1 and len(units[0]) + len(_tg_reopen_prefix(stack)) + len(suffix) > limit:
            # Last-resort character-safe split. Escaped entities stay atomic above;
            # this branch is practically only for a huge unbroken URL/string.
            raw = units[0]
            room = max(32, limit - len(_tg_reopen_prefix(stack)) - len(suffix) - 8)
            units = [raw[i:i+room] for i in range(0, len(raw), room)]
        for unit in units:
            ensure_room(unit)
            suffix2 = _tg_closing_suffix(stack)
            if len(current) + len(unit) + len(suffix2) > limit and has_visible_text(current):
                flush()
            current += unit

    for token in _TG_TOKEN_RE.split(message):
        if not token:
            continue
        if token.startswith("<") and token.endswith(">"):
            close_m = _TG_CLOSE_TAG_RE.match(token)
            open_m = _TG_OPEN_TAG_RE.match(token)
            if close_m:
                name = close_m.group(1).lower()
                # For a valid template the matching tag is normally on top.
                # Keep malformed/unknown markup verbatim rather than inventing it.
                projected = list(stack)
                for i in range(len(projected) - 1, -1, -1):
                    if projected[i][0] == name:
                        projected.pop(i)
                        break
                ensure_room(token, projected)
                current += token
                stack = projected
            elif open_m and not _TG_SELF_CLOSING_RE.match(token):
                name = open_m.group(1).lower()
                if name in _TG_SPLITTABLE_TAGS:
                    projected = stack + [(name, token)]
                    ensure_room(token, projected)
                    current += token
                    stack = projected
                else:
                    ensure_room(token)
                    current += token
            else:
                ensure_room(token)
                current += token
        else:
            for line in _tg_text_units(token):
                append_text_piece(line)

    if has_visible_text(current):
        candidate = current + _tg_closing_suffix(stack)
        if len(candidate) > limit and chunks:
            flush()
        else:
            chunks.append(candidate.rstrip())

    # Defensive cleanup and hard guarantee. In the extremely unlikely case of
    # malformed custom markup creating an oversized part, split the plain text
    # rather than silently losing content.
    final: list[str] = []
    for chunk in chunks:
        if len(chunk) <= limit:
            final.append(chunk)
            continue
        plain = tg_plain(chunk)
        for i in range(0, len(plain), limit):
            final.append(tg_escape(plain[i:i+limit]))
    return [x for x in final if x.strip()]


def render_tg_template(template: str, values: dict[str, object]) -> str:
    """Safe Telegram template rendering with literals, conditionals and loops.

    Supported syntax: {{token}}, {{#if token}}...{{/if}},
    {{#unless token}}...{{/unless}}, and {{#each top}}...{{/each}}.
    There is deliberately no eval/expression execution. Values must already be
    Telegram-HTML safe.
    """
    return render_template_advanced(str(template or ""), dict(values))


def _render_change_row_template(template: str, values: dict[str, object], *, include_rank_change: bool = True) -> str:
    """Render one change row and suppress the optional rank fragment when rank did not move.

    Older saved templates commonly end in `` · {{rank_change}}``.  Keeping this
    cleanup here preserves those templates while avoiding output such as
    ``#1 → #1`` or a dangling separator after a price-only change.
    """
    row_template = str(template or "")
    local_values = dict(values)
    if not include_rank_change:
        local_values["rank_change"] = ""
        # Remove the common optional suffix before token replacement.  The second
        # expression also handles a bare token in user-edited templates.
        row_template = re.sub(r"\s*[·•|]\s*\{\{rank_change\}\}\s*$", "", row_template)
        row_template = re.sub(r"\s*\{\{rank_change\}\}\s*$", "", row_template)
    return render_tg_template(row_template, local_values).rstrip()


def telegram_templates(settings: Optional[dict] = None, product: Optional[dict] = None) -> dict[str, str]:
    if isinstance(settings, dict):
        return product_template_set(settings, product)
    return dict(DEFAULT_TELEGRAM_TEMPLATES)


def _offer_template_values(o: Offer, rank: int, *, with_source: bool = False) -> dict[str, object]:
    prefix = f"[{source_label(o.source)}] " if with_source else ""
    shop = prefix + trim(o.shop, 38)
    return {
        "rank": str(rank),
        "shop": tg_escape(shop),
        "shop_link": tg_link(shop, o.url),
        "shop_url": tg_escape_url(o.url),
        "price": tg_escape(fmt_price(o.price)),
        "price_value": str(int(o.price)),
        "source": tg_escape(source_label(o.source)),
        "source_short": tg_escape(source_short(o.source)),
    }


def _telegram_offer_lines(offers: list[Offer], *, with_source: bool = False, templates: Optional[dict] = None) -> list[str]:
    """Template-driven TOP rows. Dynamic seller text is escaped; link HTML stays trusted."""
    t = normalize_telegram_templates(templates)
    row_template = t["top_row"]
    lines: list[str] = []
    for i, o in enumerate(offers, 1):
        lines.append(render_tg_template(row_template, _offer_template_values(o, i, with_source=with_source)))
    return lines


def _top_html(offers: list[Offer], templates: Optional[dict] = None) -> str:
    return "\n".join(_telegram_offer_lines(offers, with_source=False, templates=templates))


def _change_event_count(old: list[Offer], new: list[Offer]) -> int:
    old_map = {o.key: o for o in old}
    new_map = {o.key: o for o in new}
    old_rank = {o.key: i for i, o in enumerate(old, 1)}
    new_rank = {o.key: i for i, o in enumerate(new, 1)}
    count = 0
    for o in new:
        prev = old_map.get(o.key)
        if prev is None or prev.price != o.price or old_rank.get(o.key) != new_rank.get(o.key):
            count += 1
    count += sum(1 for o in old if o.key not in new_map)
    return count


def _change_event_count_filtered(old: list[Offer], new: list[Offer], *, include_price: bool = True, include_top: bool = True, settings: Optional[dict] = None) -> int:
    old_map = {o.key: o for o in old}
    new_map = {o.key: o for o in new}
    old_rank = {o.key: i for i, o in enumerate(old, 1)}
    new_rank = {o.key: i for i, o in enumerate(new, 1)}
    count = 0
    for o in new:
        prev = old_map.get(o.key)
        if prev is None:
            if include_top:
                count += 1
            continue
        price_changed = prev.price != o.price and price_change_meets_notification_threshold(prev.price, o.price, settings)
        rank_changed = old_rank.get(o.key) != new_rank.get(o.key)
        if (price_changed and include_price) or (rank_changed and include_top):
            count += 1
    if include_top:
        count += sum(1 for o in old if o.key not in new_map)
    return count


def _change_html(old: list[Offer], new: list[Offer], templates: Optional[dict] = None, *, include_price: bool = True, include_top: bool = True, settings: Optional[dict] = None) -> str:
    """Build only the grouped change body; outer message layout is user-editable."""
    t = normalize_telegram_templates(templates)
    old_map = {o.key: o for o in old}
    new_map = {o.key: o for o in new}
    old_rank = {o.key: i for i, o in enumerate(old, 1)}
    new_rank = {o.key: i for i, o in enumerate(new, 1)}

    price_changes: list[str] = []
    new_entries: list[str] = []
    rank_changes: list[str] = []
    out_entries: list[str] = []

    for o in new:
        prev = old_map.get(o.key)
        nr = new_rank.get(o.key)
        pr = old_rank.get(o.key) if prev is not None else None
        base = {
            "shop": tg_escape(trim(o.shop, 38)),
            "shop_link": tg_link(trim(o.shop, 38), o.url),
            "shop_url": tg_escape_url(o.url),
            "price": tg_escape(fmt_price(o.price)),
            "price_value": str(int(o.price)),
            "source": tg_escape(source_label(o.source)),
            "source_short": tg_escape(source_short(o.source)),
            "rank_old": str(pr) if pr is not None else "—",
            "rank_new": str(nr) if nr is not None else "—",
            "rank_change": tg_escape(rank_change_text(pr, nr)),
            "rank_changed": bool(pr != nr), "price_changed": bool(prev is not None and prev.price != o.price),
            "new_shop": bool(prev is None), "out_shop": False,
        }
        if prev is None:
            if include_top:
                new_entries.append(render_tg_template(t["new_entry_row"], base))
            continue

        price_changed = prev.price != o.price and price_change_meets_notification_threshold(prev.price, o.price, settings)
        rank_changed = pr != nr
        if not price_changed and not rank_changed:
            continue
        rank_text = rank_change_text(pr, nr)
        if price_changed and include_price:
            delta = o.price - prev.price
            pct = (delta / prev.price * 100.0) if prev.price else 0.0
            values = {
                **base,
                "arrow": "⬇️" if o.price < prev.price else "⬆️",
                "old_price": tg_escape(fmt_price(prev.price)),
                "new_price": tg_escape(fmt_price(o.price)),
                "old_price_value": str(int(prev.price)),
                "new_price_value": str(int(o.price)),
                "delta": tg_escape(fmt_signed_price_delta(delta)),
                "delta_value": f"{delta:+d}",
                "percent": tg_escape(fmt_signed_percent(pct)),
                "percent_value": f"{pct:+.2f}",
                "rank_change": tg_escape(rank_text),
            }
            price_changes.append(_render_change_row_template(
                t["price_change_row"], values, include_rank_change=rank_changed
            ))
        elif rank_changed and include_top:
            values = {**base, "rank_change": tg_escape(rank_text)}
            rank_changes.append(render_tg_template(t["rank_change_row"], values))

    if include_top:
        for o in [x for x in old if x.key not in new_map][:8]:
            pr = old_rank.get(o.key)
            values = {
                "shop": tg_escape(trim(o.shop, 38)),
                "shop_link": tg_link(trim(o.shop, 38), o.url),
                "shop_url": tg_escape_url(o.url),
                "price": tg_escape(fmt_price(o.price)),
                "price_value": str(int(o.price)),
                "source": tg_escape(source_label(o.source)),
                "source_short": tg_escape(source_short(o.source)),
                "rank_old": str(pr) if pr is not None else "—",
                "rank_new": "—",
                "rank_change": tg_escape(rank_change_text(pr, None)),
                "rank_changed": True, "price_changed": False, "new_shop": False, "out_shop": True,
            }
            out_entries.append(render_tg_template(t["out_entry_row"], values))

    groups = [
        ("💸", tr(settings, "Price", "Ціна"), price_changes),
        ("🆕", tr(settings, "New in TOP", "Нові в TOP"), new_entries),
        ("📈", tr(settings, "Ranks", "Позиції"), rank_changes),
        ("❌", tr(settings, "Out of TOP", "Вибули з TOP"), out_entries),
    ]
    sections: list[str] = []
    for icon, heading, items in groups:
        if not items:
            continue
        sections.append(render_tg_template(t["change_section"], {
            "icon": icon,
            "section": tg_escape(heading),
            "count": str(len(items)),
            "items": "\n".join(items),
        }))
    return "\n\n".join(sections)


def _message_values(
    target: dict,
    *,
    top: str = "",
    changes: str = "",
    error: str = "",
    offers: Optional[list[Offer]] = None,
    old: Optional[list[Offer]] = None,
    new: Optional[list[Offer]] = None,
    change_count_override: Optional[int] = None,
) -> dict[str, object]:
    now = datetime.now().astimezone()
    current_offers = list(offers if offers is not None else (new or []))
    cheapest = current_offers[0] if current_offers else None
    return {
        "product": tg_escape(target.get("name", "Product")),
        "source": tg_escape(source_label(str(target.get("source", "")))),
        "source_short": tg_escape(source_short(str(target.get("source", "")))),
        "product_url": tg_escape_url(target.get("url", "")),
        "top": top,
        "_top_items": [_offer_template_values(o, i) for i, o in enumerate(current_offers, 1)],
        "has_top": bool(current_offers),
        "has_changes": bool(changes),
        "has_error": bool(error),
        "top_count": str(len(current_offers)),
        "cheapest_shop": tg_escape(cheapest.shop if cheapest else ""),
        "cheapest_shop_link": tg_link(cheapest.shop, cheapest.url) if cheapest else "",
        "cheapest_price": tg_escape(fmt_price(cheapest.price)) if cheapest else "",
        "changes": changes,
        "change_count": str(change_count_override if change_count_override is not None else (_change_event_count(old or [], new or []) if (old is not None or new is not None) else 0)),
        "error": tg_escape(error),
        "date": now.strftime("%Y-%m-%d"),
        "time": now.strftime("%H:%M:%S"),
        "timestamp": tg_escape(now.strftime("%Y-%m-%d %H:%M:%S %z")),
        "app": tg_escape(DISPLAY_NAME),
        "version": tg_escape(APP_VERSION),
    }


def render_change_message(settings: dict, target: dict, old: list[Offer], new: list[Offer], *, include_price: bool = True, include_top: bool = True) -> str:
    t = telegram_templates(settings, target.get("_product") if isinstance(target, dict) else None)
    changes = _change_html(old, new, t, include_price=include_price, include_top=include_top, settings=settings)
    count = _change_event_count_filtered(old, new, include_price=include_price, include_top=include_top, settings=settings)
    values = _message_values(target, top=_top_html(new, t), changes=changes, offers=new, old=old, new=new, change_count_override=count)
    return render_tg_template(t["change_message"], values).strip()


def render_compact_source_changes(
    old: list[Offer],
    new: list[Offer],
    *,
    include_price: bool = True,
    include_top: bool = True,
    max_rows: int = 4,
    settings: Optional[dict] = None,
) -> list[str]:
    """Return short, source-labelled Telegram rows without repeating a source TOP."""
    old_map = {o.key: o for o in old}
    new_map = {o.key: o for o in new}
    old_rank = {o.key: i for i, o in enumerate(old, 1)}
    new_rank = {o.key: i for i, o in enumerate(new, 1)}
    rows: list[str] = []

    for offer in new:
        previous = old_map.get(offer.key)
        new_position = new_rank.get(offer.key)
        source = tg_bold(source_label(offer.source))
        shop = tg_link(trim(offer.shop, 38), offer.url)
        if previous is None:
            if include_top:
                rows.append(f"➕ {source} · {shop}: <b>{tg_escape(fmt_price(offer.price))}</b> · #{new_position}")
            continue

        old_position = old_rank.get(offer.key)
        price_changed = previous.price != offer.price and price_change_meets_notification_threshold(previous.price, offer.price, settings)
        rank_changed = old_position != new_position
        if price_changed and include_price:
            delta = offer.price - previous.price
            percent = (delta / previous.price * 100.0) if previous.price else 0.0
            arrow = "⬇️" if delta < 0 else "⬆️"
            rank_suffix = f" · {tg_escape(rank_change_text(old_position, new_position))}" if rank_changed and include_top else ""
            rows.append(
                f"{arrow} {source} · {shop}: {tg_escape(fmt_price(previous.price))} → "
                f"<b>{tg_escape(fmt_price(offer.price))}</b> "
                f"({tg_escape(fmt_signed_price_delta(delta))} / {tg_escape(fmt_signed_percent(percent))}){rank_suffix}"
            )
        elif rank_changed and include_top:
            rows.append(
                f"↕️ {source} · {shop}: {tg_escape(fmt_price(offer.price))} · "
                f"{tg_escape(rank_change_text(old_position, new_position))}"
            )

    if include_top:
        for offer in old:
            if offer.key in new_map:
                continue
            source = tg_bold(source_label(offer.source))
            shop = tg_link(trim(offer.shop, 38), offer.url)
            rows.append(f"➖ {source} · {shop}: {tg_escape(fmt_price(offer.price))} · {tr(settings, 'out of TOP', 'вибув із TOP')}")

    limit = max(1, int(max_rows or 1))
    if len(rows) > limit:
        hidden = len(rows) - limit
        suffix = tr(settings, "more change(s)", "інших змін")
        return rows[:limit] + [f"<i>… +{hidden} {suffix}</i>"]
    return rows


def render_top_with_best_deltas(
    offers: list[Offer],
    settings: Optional[dict] = None,
    *,
    limit: int = 5,
) -> list[str]:
    """Render a vertical cross-source TOP with each gap measured from Best."""
    preview = list(offers[:max(1, min(int(limit or 5), 5))])
    if not preview:
        return []
    best_price_value = preview[0].price
    lines: list[str] = []
    for rank, offer in enumerate(preview, 1):
        shop = tg_link(trim(offer.shop, 38), offer.url)
        source = tg_escape(source_label(offer.source))
        if rank == 1:
            marker = f" · ⭐ {tr(settings, 'Best', 'Найкраща')}"
        else:
            marker = f" ({tg_escape(fmt_signed_price_delta(offer.price - best_price_value))})"
        lines.append(f"{rank}. {shop} — <b>{tg_escape(fmt_price(offer.price))}</b>{marker} · {source}")
    return lines


def render_compact_product_change(
    product: dict,
    change_rows: list[str],
    combined: list[Offer],
    threshold_rows: Optional[list[str]] = None,
    *,
    top_limit: int = 5,
    settings: Optional[dict] = None,
) -> str:
    """Render one compact product block with a vertical combined TOP-5."""
    parts = [f"<b>⚡ {tg_escape(product.get('name', 'Product'))}</b>"]
    event_rows = [row for row in change_rows if str(row).strip()]
    event_rows.extend(row for row in (threshold_rows or []) if str(row).strip())
    if event_rows:
        parts.extend(["", *event_rows])
    top_lines = render_top_with_best_deltas(combined, settings, limit=top_limit)
    if top_lines:
        heading = tr(settings, "TOP across sources", "TOP серед усіх джерел")
        parts.extend(["", f"<b>💰 {heading}</b>", *top_lines])
    return "\n".join(parts).strip()


def render_initial_message(settings: dict, target: dict, offers: list[Offer]) -> str:
    t = telegram_templates(settings, target.get("_product") if isinstance(target, dict) else None)
    return render_tg_template(t["initial_message"], _message_values(target, top=_top_html(offers, t), offers=offers)).strip()


def render_check_message(settings: dict, target: dict, offers: list[Offer]) -> str:
    t = telegram_templates(settings, target.get("_product") if isinstance(target, dict) else None)
    return render_tg_template(t["check_message"], _message_values(target, top=_top_html(offers, t), offers=offers)).strip()


def render_error_message(settings: dict, target: dict, error: str) -> str:
    if settings.get("telegram_compact_mode", True):
        label = tr(settings, "error", "помилка")
        return (
            f"<b>⚠️ {tg_escape(target.get('name', 'Product'))} · "
            f"{tg_escape(source_label(str(target.get('source', ''))))} — {label}</b>\n\n{tg_escape(error)}"
        ).strip()
    t = telegram_templates(settings, target.get("_product") if isinstance(target, dict) else None)
    return render_tg_template(t["error_message"], _message_values(target, error=error)).strip()


def render_threshold_message(settings: dict, target: dict, offers: list[Offer], events: list[str]) -> str:
    t = telegram_templates(settings, target.get("_product") if isinstance(target, dict) else None)
    values = _message_values(target, top=_top_html(offers, t), offers=offers)
    values["thresholds"] = "\n".join(events)
    return render_tg_template(t["threshold_message"], values).strip()


def top_message(offers: list[Offer], title: str) -> str:
    """Backward-compatible helper using the default TOP row template."""
    return tg_bold(title) + "\n\n" + _top_html(offers, DEFAULT_TELEGRAM_TEMPLATES)


def multi_top_message(results: dict[str, list[Offer]], combined: list[Offer], title: str, *, include_combined: bool = True) -> str:
    lines = [tg_bold(title), ""]
    shown_sources = 0
    for source in ("hotline", "ekatalog"):
        offers = results.get(source) or []
        if not offers:
            continue
        shown_sources += 1
        icon = "🔥" if source == "hotline" else "🛒"
        lines.append(tg_bold(f"{icon} {source_label(source)}:"))
        lines.extend(_telegram_offer_lines(offers, templates=DEFAULT_TELEGRAM_TEMPLATES))
        lines.append("")
    if include_combined and shown_sources > 1 and combined:
        lines.append(tg_bold("💰 Найдешевші разом:"))
        lines.extend(_telegram_offer_lines(combined, with_source=True, templates=DEFAULT_TELEGRAM_TEMPLATES))
    return "\n".join(lines).strip()


def render_grouped_product_check_message(
    settings: dict,
    product: dict,
    product_targets: list[dict],
    results: dict[str, list[Offer]],
    *,
    mode: str = "check",
) -> str:
    """Render a localized check/snapshot with source sections and combined TOP-5."""
    top_n = max(1, min(5, int(settings.get("top_n", 5) or 5)))
    templates = product_template_set(settings, product)
    suffix = f" · {tr(settings, 'First snapshot', 'Перший знімок')}" if mode == "initial" else ""
    lines = [f"<b>✅ {tg_escape(product.get('name', 'Product'))}{suffix}</b>"]
    source_groups: dict[str, dict[str, list[Offer]]] = {}
    for target in product_targets:
        target_id = str(target.get("id") or "")
        offers = results.get(target_id)
        if not target_id or not offers:
            continue
        source = str(target.get("source") or offers[0].source or "")
        source_groups.setdefault(source, {})[target_id] = offers

    ordered_sources = [s for s in ("hotline", "ekatalog") if s in source_groups]
    ordered_sources.extend(sorted(s for s in source_groups if s not in ordered_sources))
    shown_sources = 0
    for source in ordered_sources:
        offers = combine_offers(source_groups[source], top_n)
        if not offers:
            continue
        shown_sources += 1
        icon = "🔶" if source == "hotline" else "🔷" if source == "ekatalog" else "▫️"
        lines.extend(["", f"<b>{icon} {tg_escape(source_label(source))}:</b>"])
        lines.extend(_telegram_offer_lines(offers, templates=templates))

    combined = product_combined_top(product_targets, results, top_n)
    if shown_sources > 1 and combined:
        heading = tr(settings, "Best across sources", "Найкращі серед усіх джерел")
        lines.extend(["", f"<b>💰 {heading}</b>"])
        lines.extend(render_top_with_best_deltas(combined, settings, limit=top_n))
    return "\n".join(lines).strip()


def diff_message(old: list[Offer], new: list[Offer], title: str) -> str:
    return tg_bold(title) + "\n\n" + _change_html(old, new, DEFAULT_TELEGRAM_TEMPLATES)


def render_template_preview(kind: str, template: str, templates: dict[str, str]) -> str:
    """Sample rendering used by the in-app editor and optional Telegram test send.

    Row templates are previewed as exactly one row.  Only ``change_section``
    renders the complete grouped change body.
    """
    t = normalize_telegram_templates(templates)
    t[kind] = template
    target = {"name": "EcoFlow DELTA 3 Max", "source": "hotline", "url": "https://hotline.ua/ua/example/?sort=priceAsc"}
    old = [
        Offer("Ready2Play", 58825, "https://hotline.ua/", "hotline"),
        Offer("GameZone", 58849, "https://hotline.ua/", "hotline"),
        Offer("Ujin", 58900, "https://hotline.ua/", "hotline"),
    ]
    new = [
        Offer("Ready2Play", 57990, "https://hotline.ua/", "hotline"),
        Offer("NewShop", 58200, "https://hotline.ua/", "hotline"),
        Offer("GameZone", 58849, "https://hotline.ua/", "hotline"),
    ]

    if kind == "top_row":
        # A row template should show one row, not a complete TOP block.
        row = _telegram_offer_lines(new[:1], templates=t)[0]
        return tg_limit("<b>📊 TOP row preview</b>\n" + row, 4000)

    # Shared sample values for row-specific previews.
    if kind == "price_change_row":
        prev, cur = old[0], new[0]
        delta = cur.price - prev.price
        pct = (delta / prev.price * 100.0) if prev.price else 0.0
        values = {
            "arrow": "⬇️" if cur.price < prev.price else "⬆️",
            "shop": tg_escape(cur.shop),
            "shop_link": tg_link(cur.shop, cur.url),
            "shop_url": tg_escape_url(cur.url),
            "old_price": tg_escape(fmt_price(prev.price)),
            "new_price": tg_escape(fmt_price(cur.price)),
            "old_price_value": str(prev.price),
            "new_price_value": str(cur.price),
            "delta": tg_escape(fmt_signed_price_delta(delta)),
            "delta_value": f"{delta:+d}",
            "percent": tg_escape(fmt_signed_percent(pct)),
            "percent_value": f"{pct:+.2f}",
            "rank_old": "1",
            "rank_new": "1",
            "rank_change": "",
            "price_changed": True, "rank_changed": False, "new_shop": False, "out_shop": False,
            "source": "Hotline",
            "source_short": "Hotline",
        }
        row = _render_change_row_template(template, values, include_rank_change=False)
        return tg_limit("<b>💸 Price-change row preview</b>\n" + row, 4000)

    if kind == "new_entry_row":
        cur = new[1]
        values = {
            "shop": tg_escape(cur.shop),
            "shop_link": tg_link(cur.shop, cur.url),
            "shop_url": tg_escape_url(cur.url),
            "price": tg_escape(fmt_price(cur.price)),
            "price_value": str(cur.price),
            "rank_new": "2",
            "rank_change": tg_escape(rank_change_text(None, 2)),
            "price_changed": False, "rank_changed": True, "new_shop": True, "out_shop": False,
            "source": "Hotline",
            "source_short": "Hotline",
        }
        return tg_limit("<b>🆕 New-in-TOP row preview</b>\n" + render_tg_template(template, values), 4000)

    if kind == "rank_change_row":
        cur = new[2]
        values = {
            "shop": tg_escape(cur.shop),
            "shop_link": tg_link(cur.shop, cur.url),
            "shop_url": tg_escape_url(cur.url),
            "price": tg_escape(fmt_price(cur.price)),
            "price_value": str(cur.price),
            "rank_old": "2",
            "rank_new": "3",
            "rank_change": tg_escape(rank_change_text(2, 3)),
            "price_changed": False, "rank_changed": True, "new_shop": False, "out_shop": False,
            "source": "Hotline",
            "source_short": "Hotline",
        }
        return tg_limit("<b>📈 Rank-only row preview</b>\n" + render_tg_template(template, values), 4000)

    if kind == "out_entry_row":
        prev = old[2]
        values = {
            "shop": tg_escape(prev.shop),
            "shop_link": tg_link(prev.shop, prev.url),
            "shop_url": tg_escape_url(prev.url),
            "price": tg_escape(fmt_price(prev.price)),
            "price_value": str(prev.price),
            "rank_old": "3",
            "rank_new": "—",
            "rank_change": tg_escape(rank_change_text(3, None)),
            "price_changed": False, "rank_changed": True, "new_shop": False, "out_shop": True,
            "source": "Hotline",
            "source_short": "Hotline",
        }
        return tg_limit("<b>❌ Out-of-TOP row preview</b>\n" + render_tg_template(template, values), 4000)

    if kind == "change_section":
        # Section template is best judged with all section types in context.
        return tg_limit("<b>⚡ Change section preview</b>\n\n" + _change_html(old, new, t), 4000)

    if kind == "change_message":
        return tg_limit(render_tg_template(template, _message_values(target, top=_top_html(new, t), changes=_change_html(old, new, t), offers=new, old=old, new=new)).strip(), 4000)
    if kind == "initial_message":
        return tg_limit(render_tg_template(template, _message_values(target, top=_top_html(new, t), offers=new)).strip(), 4000)
    if kind == "check_message":
        return tg_limit(render_tg_template(template, _message_values(target, top=_top_html(new, t), offers=new)).strip(), 4000)
    if kind == "error_message":
        return tg_limit(render_tg_template(template, _message_values(target, error="Example: source temporarily unavailable")).strip(), 4000)
    if kind == "threshold_message":
        values = _message_values(target, top=_top_html(new, t), offers=new)
        values["thresholds"] = "🎯 Target reached: <b>57 990 грн</b> ≤ 58 000 грн\n🏆 New historical low: <b>57 990 грн</b>"
        return tg_limit(render_tg_template(template, values).strip(), 4000)
    return template


class TelegramUnavailable(RuntimeError):
    """Telegram is overloaded or down: the same message is worth sending again later."""


def telegram_api(token: str, method: str, data: Optional[dict] = None) -> dict:
    # A malformed token would otherwise end up inside a URL error, and so in the log.
    if not re.fullmatch(r"[0-9]+:[A-Za-z0-9_-]+", token or ""):
        raise ValueError(tr_app("The bot token has a wrong format (expected 123456:ABC…)", "Неправильний формат токена бота (має бути 123456:ABC…)"))
    url = f"https://api.telegram.org/bot{token}/{method}"
    encoded = urllib.parse.urlencode(data or {}).encode("utf-8")
    req = urllib.request.Request(url, data=encoded, headers={"User-Agent": f"PriceMonitor/{APP_VERSION}"})
    for attempt in range(2):
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                payload = json.loads(resp.read().decode("utf-8"))
            break
        except urllib.error.HTTPError as e:
            # Telegram explains the reason in the body ("chat not found", "can't parse entities"…).
            try: answer = json.loads(e.read().decode("utf-8"))
            except Exception: answer = {}
            retry_after = (answer.get("parameters") or {}).get("retry_after") if e.code == 429 else None
            if attempt == 0 and isinstance(retry_after, int) and retry_after <= 10:
                time.sleep(retry_after)
                continue
            reason = str(answer.get("description") or f"HTTP {e.code}")
            raise (TelegramUnavailable if e.code == 429 or e.code >= 500 else RuntimeError)(reason) from None
    if not payload.get("ok"):
        raise RuntimeError(str(payload.get("description") or "Telegram API error"))
    return payload


def telegram_send(token: str, chat_id: str, message: str) -> int:
    """Send the complete Telegram message, splitting it into safe HTML parts.

    Returns the number of Telegram messages sent. Nothing is silently truncated.
    """
    parts = telegram_split_html(message, 3600)
    if not parts:
        return 0
    total = len(parts)
    for index, part in enumerate(parts, 1):
        # A subtle continuation marker makes multi-part alerts easy to follow.
        # Keep it outside user templates so templates remain fully portable.
        payload = part
        if total > 1:
            marker = f"<i>↪ {tr_app('Part', 'Частина')} {index}/{total}</i>\n"
            # 3600 leaves ample space for this marker under Telegram's 4096 cap.
            payload = marker + part
        telegram_api(token, "sendMessage", {
            "chat_id": chat_id,
            "text": payload,
            "parse_mode": "HTML",
            "disable_web_page_preview": "true",
        })
        if total > 1 and index < total:
            time.sleep(0.12)
    return total

def telegram_detect_chat_id(token: str) -> str:
    payload = telegram_api(token, "getUpdates", {"limit": 100, "timeout": 0})
    for update in reversed(payload.get("result", [])):
        for key in ("message", "edited_message", "channel_post", "my_chat_member"):
            obj = update.get(key) or {}
            chat = obj.get("chat") or {}
            if "id" in chat:
                return str(chat["id"])
    raise RuntimeError(tr_app("Chat ID not found. Send your bot any message in Telegram first.", "Chat ID не знайдено. Спочатку напиши щось своєму боту в Telegram."))


def compact_error_string(value: str, limit: int = 220) -> str:
    value = re.sub(r"\s+", " ", value or "").strip()
    return value if len(value) <= limit else value[: limit - 1] + "…"


def error_without_debug(value: object) -> str:
    """Error text without the paths of saved debug pages (new on every check, useless in an alert)."""
    return re.sub(r";\s*debug=.*$", "", str(value or ""), flags=re.S).strip()


def error_signature(target_id: str, error: object) -> str:
    """Same problem -> same signature, so it is reported once per 6 hours and not on every check."""
    text = re.sub(r"\d+", "#", error_without_debug(error))
    return hashlib.sha1(f"{target_id}:{text}".encode("utf-8", errors="ignore")).hexdigest()


def compact_exception(e: Exception) -> str:
    return f"{type(e).__name__}: {compact_error_string(str(e), 700)}"


class CheckCancelled(Exception):
    """Raised when the user requests cancellation of the current price check."""


def raise_if_check_cancelled(cancel_event: Optional[threading.Event]) -> None:
    if cancel_event is not None and cancel_event.is_set():
        raise CheckCancelled("Check stopped by the user")


# ---------------------------- app -------------------------------------

class MonitorApp:
    def __init__(self):
        self.settings = load_settings()
        # Materialize defaults/migrated settings into the portable data folder immediately.
        if not SETTINGS_FILE.exists():
            save_settings(self.settings)
        self.show_on_start = "--settings" in sys.argv or not bool(self.settings.get("start_in_tray", True))
        self._tray_update_version = ""
        self.settings_lock = threading.RLock()
        self.check_lock = threading.Lock()
        self.stop_event = threading.Event()
        # Cancels only the CURRENT/pending price check. It does not exit the app
        # and it does not disable future scheduled checks.
        self.check_cancel_event = threading.Event()
        self.wake_event = threading.Event()
        self.schedule_lock = threading.Lock()
        self.force_check = False
        self.force_product_ids: set[str] = set()
        self.check_running = False  # guarded by schedule_lock
        self._check_failures = 0
        self._quiet_items: Optional[list[dict]] = None
        self.product_due: dict[str, float] = {}
        self.reschedule = False
        self.status = startup_status(self.settings)
        self.next_check_ts: Optional[float] = None
        self.ui_queue: queue.Queue = queue.Queue()

        self.icon = pystray.Icon(APP_NAME, create_icon(), DISPLAY_NAME)
        self.icon.menu = pystray.Menu(
            pystray.MenuItem(tr(self.settings,"Open Price Monitor","Відкрити Price Monitor"), self.on_open_main, default=True),
            pystray.MenuItem(lambda item: tr(self.settings, f"Update available: {self._tray_update_version}", f"Доступне оновлення: {self._tray_update_version}"),
                             self.on_show_update, visible=lambda item: bool(self._tray_update_version)),
            pystray.MenuItem(tr(self.settings,"Settings","Налаштування"), self.on_settings),
            pystray.MenuItem(lambda item: self.status, None, enabled=False),
            pystray.Menu.SEPARATOR,
            pystray.MenuItem(tr(self.settings,"Check now","Перевірити зараз"), self.on_check_now),
            pystray.MenuItem(tr(self.settings,"Stop current check","Зупинити поточну перевірку"), self.on_stop_check),
            pystray.MenuItem(tr(self.settings,"Show last prices","Показати останні ціни"), self.on_show_prices),
            pystray.MenuItem(tr(self.settings,"Open data folder","Відкрити папку даних"), self.on_open_folder),
            pystray.Menu.SEPARATOR,
            pystray.MenuItem(tr(self.settings,"Exit","Вийти"), self.on_exit),
        )

        self.root = None
        self.main_notebook = None
        self.vars: dict[str, object] = {}
        self.targets_data: list[dict] = [dict(t) for t in self.settings.get("targets", [])]
        self.products_data: list[dict] = [dict(p) for p in self.settings.get("products", [])]
        self.targets_tree = None
        self.new_target_url_var = None
        self.product_url_entry = None
        self.status_var = None
        self.next_var = None
        self.last_var = None
        self.last_error_var = None
        self.last_error_time_var = None
        self.telegram_status_var = None
        self.telegram_templates_data: dict[str, str] = normalize_telegram_templates(self.settings.get("telegram_templates"))
        self.telegram_test_bot_token_data = str(self.settings.get("telegram_template_test_bot_token", ""))
        self.telegram_test_chat_id_data = str(self.settings.get("telegram_template_test_chat_id", ""))
        self.checking_options_data = {key: self.settings.get(key, DEFAULT_SETTINGS[key]) for key in ("browser_channel", "browser_headless", "browser_navigation_timeout_seconds", "source_retry_count", "source_retry_delay_seconds", "challenge_wait_seconds", "ekatalog_browser_wait_seconds", "ekatalog_browser_load_more_wait_seconds", "ekatalog_browser_max_load_more_clicks", "ekatalog_browser_model_timeout_seconds", "save_debug_html_on_error", "browser_light_mode")}
        self.save_status_var = None
        self.log_text = None
        self._last_log_snapshot = ""

    def current_settings(self) -> dict:
        with self.settings_lock:
            return dict(self.settings)

    def t(self, english: str, ukrainian: str) -> str:
        return tr(self.current_settings(), english, ukrainian)

    def ask_yes_no(self, message: str, *, parent=None, title: Optional[str] = None) -> bool:
        """App-language confirmation with localized buttons (independent of OS locale)."""
        owner = parent or self.root
        result = {"value": False}
        win = tk.Toplevel(owner)
        win.title(title or DISPLAY_NAME)
        win.transient(owner)
        win.resizable(False, False)
        set_tk_window_icon(win)
        body = ttk.Frame(win, padding=16)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=message, wraplength=560, justify="left").pack(fill="x")
        buttons = ttk.Frame(body)
        buttons.pack(fill="x", pady=(16, 0))

        def finish(value: bool):
            result["value"] = value
            win.destroy()

        no = ttk.Button(buttons, text=self.t("No", "Ні"), command=lambda: finish(False))
        no.pack(side="right")
        yes = ttk.Button(buttons, text=self.t("Yes", "Так"), command=lambda: finish(True))
        yes.pack(side="right", padx=(0, 8))
        win.protocol("WM_DELETE_WINDOW", lambda: finish(False))
        win.bind("<Escape>", lambda _e: finish(False))
        win.bind("<Return>", lambda _e: finish(True))
        win.update_idletasks()
        win.geometry(f"{max(ui_px(600), win.winfo_reqwidth())}x{min(max(win.winfo_reqheight(), ui_px(150)), ui_px(420))}")
        win.grab_set()
        yes.focus_set()
        owner.wait_window(win)
        return bool(result["value"])

    def ask_yes_no_cancel(self, message: str, *, parent=None, title: Optional[str] = None) -> Optional[bool]:
        """App-language three-way confirmation: True=yes, False=no, None=cancel."""
        owner = parent or self.root
        result = {"value": None}
        win = tk.Toplevel(owner)
        win.title(title or DISPLAY_NAME)
        win.transient(owner)
        win.resizable(False, False)
        set_tk_window_icon(win)
        body = ttk.Frame(win, padding=16)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=message, wraplength=600, justify="left").pack(fill="x")
        buttons = ttk.Frame(body)
        buttons.pack(fill="x", pady=(16, 0))

        def finish(value):
            result["value"] = value
            win.destroy()

        ttk.Button(buttons, text=self.t("Cancel", "Скасувати"), command=lambda: finish(None)).pack(side="right")
        ttk.Button(buttons, text=self.t("No", "Ні"), command=lambda: finish(False)).pack(side="right", padx=(0, 8))
        yes = ttk.Button(buttons, text=self.t("Yes", "Так"), command=lambda: finish(True))
        yes.pack(side="right", padx=(0, 8))
        win.protocol("WM_DELETE_WINDOW", lambda: finish(None))
        win.bind("<Escape>", lambda _e: finish(None))
        win.bind("<Return>", lambda _e: finish(True))
        win.update_idletasks()
        win.geometry(f"{max(ui_px(640), win.winfo_reqwidth())}x{min(max(win.winfo_reqheight(), ui_px(170)), ui_px(460))}")
        win.grab_set()
        yes.focus_set()
        owner.wait_window(win)
        return result["value"]

    def ask_text(self, prompt: str, *, parent=None, title: Optional[str] = None, initialvalue: str = "") -> Optional[str]:
        """Single-line input dialog whose controls follow the application language."""
        owner = parent or self.root
        result = {"value": None}
        win = tk.Toplevel(owner)
        win.title(title or DISPLAY_NAME)
        win.transient(owner)
        win.resizable(False, False)
        set_tk_window_icon(win)
        body = ttk.Frame(win, padding=16)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=prompt, wraplength=600, justify="left").pack(fill="x")
        value = tk.StringVar(value=str(initialvalue or ""))
        entry = ttk.Entry(body, textvariable=value)
        entry.pack(fill="x", pady=(10, 0))
        buttons = ttk.Frame(body)
        buttons.pack(fill="x", pady=(16, 0))

        def finish(accepted: bool):
            result["value"] = value.get() if accepted else None
            win.destroy()

        ttk.Button(buttons, text=self.t("Cancel", "Скасувати"), command=lambda: finish(False)).pack(side="right")
        ok = ttk.Button(buttons, text=self.t("OK", "Гаразд"), command=lambda: finish(True))
        ok.pack(side="right", padx=(0, 8))
        win.protocol("WM_DELETE_WINDOW", lambda: finish(False))
        win.bind("<Escape>", lambda _e: finish(False))
        win.bind("<Return>", lambda _e: finish(True))
        win.update_idletasks()
        win.geometry(f"{max(ui_px(640), win.winfo_reqwidth())}x{min(max(win.winfo_reqheight(), ui_px(170)), ui_px(360))}")
        win.grab_set()
        entry.focus_set()
        entry.selection_range(0, "end")
        owner.wait_window(win)
        return result["value"]

    def show_message(self, message: str, *, parent=None, title: Optional[str] = None) -> None:
        """Modal app message with an application-language acknowledgement button."""
        owner = parent or self.root
        win = tk.Toplevel(owner)
        win.title(title or DISPLAY_NAME)
        win.transient(owner)
        win.resizable(False, False)
        set_tk_window_icon(win)
        body = ttk.Frame(win, padding=16)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=message, wraplength=600, justify="left").pack(fill="x")
        buttons = ttk.Frame(body)
        buttons.pack(fill="x", pady=(16, 0))
        ok = ttk.Button(buttons, text=self.t("OK", "Гаразд"), command=win.destroy)
        ok.pack(side="right")
        win.protocol("WM_DELETE_WINDOW", win.destroy)
        win.bind("<Escape>", lambda _e: win.destroy())
        win.bind("<Return>", lambda _e: win.destroy())
        win.update_idletasks()
        win.geometry(f"{max(ui_px(640), win.winfo_reqwidth())}x{min(max(win.winfo_reqheight(), ui_px(150)), ui_px(420))}")
        win.grab_set()
        ok.focus_set()
        owner.wait_window(win)

    def interval_seconds(self) -> float:
        try:
            minutes = float(self.current_settings().get("interval_minutes", 15))
        except Exception:
            minutes = 15
        return max(30.0, min(minutes * 60.0, 30 * 24 * 3600.0))

    def _record_notification(self, channel: str, status: str, message: str, metadata: Optional[dict] = None):
        meta = dict(metadata or {})
        try:
            append_jsonl(NOTIFICATION_HISTORY_FILE, {
                "timestamp": now_str(), "channel": channel, "status": status,
                "product": str(meta.get("product") or ""), "source": str(meta.get("source") or ""),
                "event": str(meta.get("event") or "notification"), "message": str(message or ""),
            })
        except OSError as e:
            log(f"Could not write notification history: {e}")

    def notify_local(self, title: str, message: str, metadata: Optional[dict] = None):
        if not self.current_settings().get("local_notifications_enabled", True):
            return
        try:
            self.icon.notify(compact_error_string(message, 230), compact_error_string(title, 60))
            self._record_notification("Windows", "sent", message, metadata)
        except Exception as e:
            log(f"Local notification failed: {e}")
            self._record_notification("Windows", f"failed: {e}", message, metadata)

    def _in_quiet_hours(self, st: dict) -> bool:
        return in_quiet_hours(datetime.now().astimezone(), bool(st.get("quiet_hours_enabled", False)), str(st.get("quiet_hours_start", "23:00")), str(st.get("quiet_hours_end", "08:00")))

    def _quiet_queue(self) -> list[dict]:
        """Messages waiting for delivery: held back by quiet hours or by a lost connection."""
        if self._quiet_items is None:
            items = _read_json(QUIET_QUEUE_FILE).get("items")
            self._quiet_items = [x for x in items if isinstance(x, dict)] if isinstance(items, list) else []
        return list(self._quiet_items)

    def _save_quiet_queue(self, items: list[dict]):
        # Memory is the source of truth: a failed write must not send the same message twice.
        self._quiet_items = list(items[-100:])
        try:
            write_text_atomic(QUIET_QUEUE_FILE, json.dumps({"items": self._quiet_items}, ensure_ascii=False, indent=2))
        except OSError as e:
            log(f"Could not save the queue of delayed notifications: {e}")

    def flush_quiet_queue(self):
        """Deliver waiting messages. Each one leaves the queue only after it was sent."""
        st = self.current_settings()
        if self._in_quiet_hours(st):
            return
        items = self._quiet_queue()
        if not items:
            return
        if not st.get("telegram_enabled", False):
            self._save_quiet_queue([])
            log(f"Telegram is off: {len(items)} delayed notification(s) dropped")
            return
        groups = [items] if st.get("telegram_digest_mode", False) and len(items) > 1 else [[x] for x in items]
        sent = 0
        for group in groups:
            if len(group) > 1:
                heading = tr(st, f"queued updates ({len(group)})", f"відкладені оновлення ({len(group)})")
                message = f"<b>🌅 Price Monitor — {heading}</b>\n\n" + "\n\n".join(str(x.get("message") or "") for x in group)
                metadata = {"event": "quiet_digest"}
            else:
                message = str(group[0].get("message") or "")
                metadata = group[0].get("metadata") if isinstance(group[0].get("metadata"), dict) else {}
            result = self.notify_telegram(message, metadata=metadata, bypass_quiet=True) if message.strip() else "sent"
            if result in {"offline", "skipped"}:
                break  # nothing can be delivered right now; the rest stays queued
            if result == "failed":  # Telegram refused this message; do not retry it forever
                for x in group:
                    x["attempts"] = int(x.get("attempts") or 0) + 1
                done = {id(x) for x in group if x["attempts"] >= 5}
            else:
                sent += len(group)
                done = {id(x) for x in group}
            self._save_quiet_queue([x for x in self._quiet_queue() if id(x) not in done])
        log(f"Delayed notifications sent: {sent} of {len(items)}")

    def _enqueue_notification(self, message: str, metadata: Optional[dict]) -> None:
        self._save_quiet_queue([*self._quiet_queue(), {"message": message, "metadata": dict(metadata or {}), "queued_at": now_str()}])

    def notify_telegram(self, message: str, *, error: bool = False, metadata: Optional[dict] = None, critical: bool = False, bypass_quiet: bool = False) -> str:
        """Send through the main bot.

        Returns "sent", "queued" (quiet hours or no connection), "off", "skipped" (no token or
        chat), "failed" (Telegram refused the message) or "offline" (not delivered, not queued).
        """
        st = self.current_settings()
        if not st.get("telegram_enabled", False):
            return "off"
        if error and not st.get("telegram_notify_errors", True):
            return "off"
        if not bypass_quiet and self._in_quiet_hours(st):
            if not (critical and st.get("quiet_hours_critical_bypass", True)):
                self._enqueue_notification(message, metadata)
                log("Telegram queued due to quiet hours")
                self._record_notification("Telegram", "queued (quiet hours)", message, metadata)
                return "queued"
        token = str(st.get("telegram_bot_token", "")).strip()
        chat_id = str(st.get("telegram_chat_id", "")).strip()
        if not token or not chat_id:
            log("Telegram enabled but token/chat_id missing")
            self._record_notification("Telegram", "skipped: credentials missing", message, metadata)
            return "skipped"
        try:
            part_count = telegram_send(token, chat_id, message)
        except (OSError, TelegramUnavailable) as e:
            # No connection. The price baseline has already moved on, so keep the alert for later.
            keep = not bypass_quiet and not error
            log(f"Telegram is unreachable{'; the message will be sent later' if keep else ''}: {e}")
            if keep:
                self._enqueue_notification(message, metadata)
            self._record_notification("Telegram", f"{'queued (no connection)' if keep else 'failed'}: {e}", message, metadata)
            self.ui_queue.put(("telegram_status", self.t(f"Telegram error: {e}", f"Помилка Telegram: {e}")))
            return "queued" if keep else "offline"
        except Exception as e:
            log(f"Telegram send failed: {e}")
            self._record_notification("Telegram", f"failed: {e}", message, metadata)
            self.ui_queue.put(("telegram_status", self.t(f"Telegram error: {e}", f"Помилка Telegram: {e}")))
            return "failed"
        if part_count > 1:
            log(f"Telegram message split into {part_count} parts; full content delivered")
            self.ui_queue.put(("telegram_status", self.t(f"Telegram sent in {part_count} parts ✅", f"Надіслано в Telegram частинами: {part_count} ✅")))
        self._record_notification("Telegram", "sent" if part_count <= 1 else f"sent ({part_count} parts)", message, metadata)
        return "sent"

    def refresh_menu(self):
        try: self.icon.update_menu()
        except Exception: pass

    def request_check(self):
        # The worker clears the cancellation flag itself; doing it here would undo a Stop in progress.
        with self.schedule_lock: self.force_check = True
        self.wake_event.set()

    def request_stop_check(self):
        # Also cancel a manual check that has been queued but has not started yet.
        with self.schedule_lock:
            pending = self.force_check or bool(self.force_product_ids)
            self.force_check = False
            self.force_product_ids.clear()
            running = self.check_running
            if running:
                self.check_cancel_event.set()
        if running:
            self.update_status(self.t("Stopping current check…", "Зупиняю поточну перевірку…"))
            log("Stop requested by user; the current check will be cancelled")
        elif pending:
            self.update_status(self.t("Idle · queued check cancelled", "Очікування · перевірку в черзі скасовано"))
            log("Stop requested by user; the queued check was cancelled")
        else:
            self.update_status(self.t("Idle · no active check to stop", "Очікування · активної перевірки немає"))
            log("Stop requested by user, but no check is active")
        self.wake_event.set()

    def request_reschedule(self):
        with self.schedule_lock: self.reschedule = True
        self.wake_event.set()

    def on_check_now(self, icon=None, item=None): self.request_check()
    def on_stop_check(self, icon=None, item=None): self.request_stop_check()
    def on_open_main(self, icon=None, item=None): self.ui_queue.put(("show_main",))
    def on_settings(self, icon=None, item=None): self.ui_queue.put(("show_settings",))
    def on_show_update(self, icon=None, item=None): self.ui_queue.put(("show_update",))

    def set_update_badge(self, version: str) -> None:
        """Show (or clear) the "update available" dot, tooltip and menu item on the tray icon."""
        version = str(version or "")
        if version == self._tray_update_version:
            return
        self._tray_update_version = version
        try:
            self.icon.icon = create_icon(badge=bool(version))
            self.icon.title = f"{DISPLAY_NAME} — {self.t('update', 'оновлення')} {version}" if version else DISPLAY_NAME
            self.icon.update_menu()
        except Exception as e:
            log(f"Could not update tray badge: {e}")

    def on_show_prices(self, icon=None, item=None):
        state=load_state(); tstates=state.get("targets") if isinstance(state.get("targets"),dict) else {}; lines=[]
        st=self.current_settings(); targets=[normalize_target(t) for t in st.get("targets",[]) if isinstance(t,dict)]; products=[normalize_product(p) for p in st.get("products",[]) if isinstance(p,dict)]
        for p in products:
            if not p.get("enabled",True):continue
            offers_by={}
            for t in targets_for_product(targets,p["id"]):
                if not t.get("enabled",True):continue
                ts=tstates.get(t["id"],{}) if isinstance(tstates,dict) else {}; offers=self._load_target_old(ts if isinstance(ts,dict) else {},t.get("source","hotline"))
                if offers:offers_by[t["id"]]=offers
            combined=combine_offers(offers_by,int(st.get("top_n",5) or 5)) if offers_by else []
            if combined:lines.append(f"{p['name']} — {fmt_price(combined[0].price)} [{source_label(combined[0].source)}]")
        self.notify_local(self.t("Price Monitor — last best prices","Price Monitor — останні найкращі ціни"),"\n".join(lines[:12]) if lines else self.t("No successful price snapshots yet.","Ще немає успішних знімків цін."))
        self.ui_queue.put(("show",))

    def on_open_folder(self, icon=None, item=None):
        APP_DIR.mkdir(parents=True, exist_ok=True)
        if os.name == "nt": os.startfile(APP_DIR)  # type: ignore[attr-defined]
        else: subprocess.Popen(["xdg-open", str(APP_DIR)])

    def on_open_backups_folder(self):
        BACKUPS_DIR.mkdir(parents=True, exist_ok=True)
        if os.name == "nt": os.startfile(BACKUPS_DIR)  # type: ignore[attr-defined]
        else: subprocess.Popen(["xdg-open", str(BACKUPS_DIR)])

    def on_exit(self, icon=None, item=None):
        self.stop_event.set(); self.wake_event.set()
        try: self.icon.stop()
        except Exception: pass
        self.ui_queue.put(("exit",))

    def update_status(self, text: str):
        self.status = text; self.refresh_menu(); self.ui_queue.put(("status", text))

    def _begin_check_state(self) -> dict:
        """Start a check with no stale cycle-level error in persistent state or UI."""
        state = load_state(strict=True)  # a locked file must not turn into an empty baseline
        state["last_error"] = ""
        state["last_error_time"] = ""
        save_state(state)
        self.ui_queue.put(("last_error", "—"))
        self.ui_queue.put(("last_error_time", "—"))
        return state

    def _load_target_old(self, target_state: dict, source: str) -> list[Offer]:
        out = []
        for x in target_state.get("offers", []) if isinstance(target_state.get("offers"), list) else []:
            if not isinstance(x, dict): continue
            item = dict(x); item.setdefault("source", source)
            try: out.append(Offer(**item))
            except Exception: pass
        return out

    def _fetch_target_offers(self, settings: dict, target: dict) -> list[Offer]:
        source=str(target.get("source","")); url=str(target.get("url",""))
        retries=max(0,min(int(settings.get("source_retry_count",1) or 0),3))
        delay=max(0.5,min(float(settings.get("source_retry_delay_seconds",3) or 3),30.0))
        for attempt in range(retries+1):
            # A retry after a failed light-mode attempt loads the page fully (anti-bot pages may need third-party scripts).
            cfg = settings if attempt == 0 or not settings.get("browser_light_mode", True) else {**settings, "browser_light_mode": False}
            if cfg is not settings: log(f"{source_label(source)}: retrying with full page loading")
            try:
                offers = fetch_hotline_offers(cfg,url,self.check_cancel_event) if source=="hotline" else fetch_ekatalog_offers(cfg,url,self.check_cancel_event)
                return canonicalize_offers(offers, settings.get("seller_aliases", {}))[:int(settings.get("top_n",5) or 5)]
            except CheckCancelled:
                raise
            except Exception as e:
                if attempt>=retries: raise
                log(f"{source_label(source)} check failed ({attempt+1}/{retries+1}); retrying in {delay:g}s: {compact_exception(e)}")
                self._wait_cancelable(delay)
        return []

    def _wait_cancelable(self, seconds: float):
        end=time.monotonic()+max(0.0,seconds)
        while time.monotonic()<end:
            raise_if_check_cancelled(self.check_cancel_event)
            time.sleep(min(0.25,max(0.0,end-time.monotonic())))

    def _build_cycle_digest(self, messages: list[tuple[dict,str,bool]], *, compact: bool = False, kind: str = "changes") -> tuple[str,bool]:
        if not messages:return "",False
        critical=any(x[2] for x in messages)
        st=self.current_settings(); count=len(messages)
        if kind == "initial":
            title=tr(st,f"📸 Price Monitor · {count} first snapshot(s)",f"📸 Price Monitor · перших знімків: {count}")
        elif kind == "check":
            title=tr(st,f"📊 Price Monitor · {count} product(s) checked",f"📊 Price Monitor · перевірено товарів: {count}")
        else:
            title=tr(st,f"📉 Price Monitor · {count} product(s) changed",f"📉 Price Monitor · змінено товарів: {count}")
        parts=[f"<b>{title}</b>"]
        parts.extend(msg for _product,msg,_critical in messages)
        return "\n\n".join(parts),critical

    def _baseline_offers(self, product: dict, targets: list[dict], target_states: dict, results: dict, settings: dict) -> dict[str, list[Offer]]:
        """Confirmed offers per source.

        A source that failed this time counts with its last known prices while those are recent,
        so one broken source neither blocks target-price alerts nor fakes a price jump.
        """
        max_age=max(86400.0,2*product_interval_seconds(product,settings)); out:dict[str,list[Offer]]={}
        for t in targets:
            ts=target_states.get(t["id"]); ts=ts if isinstance(ts,dict) else {}
            if t["id"] not in results:
                try: age=time.time()-datetime.strptime(str(ts.get("last_success") or ""),"%Y-%m-%d %H:%M:%S %z").timestamp()
                except ValueError: continue
                if age>max_age: continue
            offers=self._load_target_old(ts,t["source"])
            if offers: out[t["id"]]=offers
        return out

    def check_once(self, product_ids: Optional[set[str]] = None) -> bool:
        """Check the due products. False: could not start, a backup or restore is using the data."""
        if not self.check_lock.acquire(blocking=False):
            return False
        try:
            settings=self.current_settings(); products=[normalize_product(p) for p in settings.get("products",[]) if isinstance(p,dict)]
            if product_ids is not None: products=[p for p in products if p["id"] in product_ids]
            products=[p for p in products if p.get("enabled",True)]
            targets_all=[normalize_target(t) for t in settings.get("targets",[]) if isinstance(t,dict)]
            targets=[t for t in targets_all if t.get("enabled",True) and str(t.get("product_id")) in {p["id"] for p in products}]
            products=[p for p in products if any(str(t.get("product_id"))==p["id"] for t in targets)]
            if not products:
                self.update_status(self.t("Idle · no due enabled products","Очікування · немає увімкнених товарів для перевірки")); return True
            self.flush_quiet_queue()
            browser_name={"msedge":"Edge","chrome":"Chrome"}.get(str(settings.get("browser_channel","msedge")),str(settings.get("browser_channel","msedge")))
            self.update_status(self.t(f"Checking 0/{len(products)} products…",f"Перевіряю 0/{len(products)} товарів…")); log(f"Check started ({browser_name}, headless={bool(settings.get('browser_headless',True))}); products={len(products)}, sources={len(targets)}")
            state=self._begin_check_state(); target_states=state.get("targets") if isinstance(state.get("targets"),dict) else {}; product_states=state.get("products") if isinstance(state.get("products"),dict) else {}
            legacy_sources=state.get("sources") if isinstance(state.get("sources"),dict) else {}; claimed_legacy:set[str]=set()
            results:dict[str,list[Offer]]={}; errors:dict[str,str]={}; cycle_error_time=""; pending_targets:set[str]=set(); changed_products:set[str]=set(); source_events:dict[str,list[tuple[dict,str,bool]]]={}; compact_source_events:dict[str,list[str]]={}; initial_events:dict[str,list[tuple[dict,str,bool]]]={}; cancelled=False
            processed_products=0
            for product in products:
                pid=product["id"]; ptargets=[t for t in targets if str(t.get("product_id"))==pid]
                for target in ptargets:
                    if self.check_cancel_event.is_set(): cancelled=True; break
                    tid=target["id"]; source=target["source"]; label=source_label(source); name=product["name"]
                    runtime_target=dict(target); runtime_target["name"]=name; runtime_target["_product"]=product
                    self.update_status(self.t(f"Checking {processed_products+1}/{len(products)} · {name} · {label}…",f"Перевіряю {processed_products+1}/{len(products)} · {name} · {label}…"))
                    prev_state=target_states.get(tid) if isinstance(target_states.get(tid),dict) else {}
                    if not prev_state and source in legacy_sources and source not in claimed_legacy:
                        old_src=legacy_sources.get(source)
                        if isinstance(old_src,dict): prev_state=dict(old_src); claimed_legacy.add(source); log(f"Migrated legacy {label} baseline -> {name}")
                    old=self._load_target_old(prev_state,source); old_id=str(prev_state.get("snapshot_id", "")) if isinstance(prev_state,dict) else ""
                    try:
                        offers=self._fetch_target_offers(settings,target)
                        # Anomaly protection compares the current cheapest price to the committed baseline.
                        suspicious,pct=suspicious_price_change(old,offers,float(product["anomaly_percent"]))  # 0 = off
                        if suspicious:
                            log(f"{name} [{label}] suspicious price movement {pct:.1f}% detected")
                            if product.get("verify_suspicious",True):
                                delay=int(product.get("verification_delay_seconds") or 30); log(f"{name} [{label}] verification pass scheduled in {delay}s")
                                self._wait_cancelable(delay); verified=self._fetch_target_offers(settings,target); a=best_price(offers); b=best_price(verified)
                                tolerance=max(100,int((a or 0)*0.02))
                                if not a or not b or abs(a-b)>tolerance:
                                    raise RuntimeError(self.t(f"Suspicious price change ({pct:.1f}%) was not confirmed by a second check",f"Підозрілу зміну ціни ({pct:.1f}%) не підтвердила повторна перевірка"))
                                offers=verified; log(f"{name} [{label}] suspicious change confirmed by second pass: {b}")
                            else:
                                raise RuntimeError(self.t(f"Suspicious price change ({pct:.1f}%) blocked by anomaly protection",f"Підозрілу зміну ціни ({pct:.1f}%) заблоковано захистом від аномалій"))
                        results[tid]=offers; write_history(runtime_target,offers)
                        first=not old or not old_id; new_id=snapshot_id(offers); changed=(not first and old_id!=new_id)
                        # Anti-flapping: pure TOP membership/rank changes require N identical observations. Price changes of an existing seller remain immediate.
                        confirm=max(1,int(product.get("confirm_top_checks") or 1)); structure=changed and top_membership_or_rank_changed(old,offers); common_price=changed and common_shop_price_changed(old,offers)
                        if structure and not common_price and confirm>1:
                            candidate=str(prev_state.get("candidate_snapshot_id") or ""); count=int(prev_state.get("candidate_count") or 0)
                            count=count+1 if candidate==new_id else 1
                            if count<confirm:
                                keep=dict(prev_state) if isinstance(prev_state,dict) else {}
                                keep.update({"name":name,"url":target["url"],"source":source,"product_id":pid,"candidate_snapshot_id":new_id,"candidate_count":count,"candidate_offers":[asdict(o) for o in offers],"last_observed_offers":[asdict(o) for o in offers],"last_success":now_str(),"health":"Pending confirmation","last_error":"","last_error_time":""})
                                target_states[tid]=keep; pending_targets.add(tid); log(f"{name} [{label}] TOP change pending confirmation {count}/{confirm}; no alert/baseline commit")
                                continue
                        prices_or_shops_changed=(not first) and price_state_id(old)!=price_state_id(offers)
                        target_states[tid]={"name":name,"url":target["url"],"source":source,"product_id":pid,"offers":[asdict(o) for o in offers],"snapshot_id":new_id,"last_success":now_str(),"health":"OK","last_error":"","last_error_time":"","candidate_snapshot_id":"","candidate_count":0}
                        log(f"{name} [{label}] TOP: "+" | ".join(f"{o.shop}={o.price}" for o in offers))
                        if changed:
                            changed_products.add(pid)
                            has_price_change = significant_common_shop_price_changed(old, offers, settings)
                            has_top_change = top_membership_or_rank_changed(old, offers)
                            want_price = bool(settings.get("notify_on_price_change", True)) and has_price_change
                            want_top = bool(settings.get("notify_on_top_change", True)) and has_top_change
                            if not (prices_or_shops_changed or not settings.get("telegram_skip_unchanged", True)):
                                log(f"{name} [{label}]: order-only change suppressed")
                            elif (want_price or want_top) and product.get("notify",True) and target.get("notify",True):
                                 msg = render_change_message(settings, runtime_target, old, offers, include_price=want_price, include_top=want_top)
                                 if msg.strip():
                                     source_events.setdefault(pid,[]).append((runtime_target,msg,False))
                                     compact_source_events.setdefault(pid,[]).extend(
                                         render_compact_source_changes(old, offers, include_price=want_price, include_top=want_top, settings=settings)
                                     )
                            elif common_shop_price_changed(old, offers) and not has_price_change:
                                log(f"{name} [{label}]: price change below normal notification threshold")
                            elif has_price_change or has_top_change:
                                log(f"{name} [{label}]: change ignored by notification type settings")
                        elif first and product.get("notify",True) and target.get("notify",True):
                            initial_events.setdefault(pid,[]).append((runtime_target,render_initial_message(settings,runtime_target,offers),False))
                    except CheckCancelled:
                        cancelled=True; log(f"{name} [{label}]: current check cancelled by user"); break
                    except Exception as e:
                        err=error_without_debug(compact_exception(e)); errors[tid]=f"{name} · {label}: {err}"; cycle_error_time=now_str(); log(f"{name} [{label}] ERROR: {type(e).__name__}: {e}\n{traceback.format_exc()}")
                        keep=dict(prev_state) if isinstance(prev_state,dict) else {}; keep.update({"name":name,"url":target["url"],"source":source,"product_id":pid,"health":"Error","last_error":err,"last_error_time":cycle_error_time}); target_states[tid]=keep
                        sig=error_signature(tid,e); sig_key,ts_key=f"last_error_sig_{tid}",f"last_error_notify_ts_{tid}"; last_ts=float(state.get(ts_key,0) or 0)
                        if product.get("notify",True) and target.get("notify",True) and (sig!=state.get(sig_key) or time.time()-last_ts>21600):
                            meta={"product":name,"source":label,"event":"error"}; self.notify_local(f"{name} — {tr(settings, 'error', 'помилка')}",compact_error_string(error_without_debug(e),220),meta); self.notify_telegram(render_error_message(settings,runtime_target,err),error=True,metadata=meta); state[sig_key]=sig; state[ts_key]=time.time()
                if cancelled:break
                processed_products+=1

            # Aggregate each logical product across its sources, evaluate thresholds and maintain historical lows.
            threshold_events:dict[str,tuple[str,bool,list[str]]]={}
            for product in products:
                pid=product["id"]; pts=[t for t in targets if str(t.get("product_id"))==pid]; top_n=int(settings.get("top_n",5) or 5); pprev=product_states.get(pid) if isinstance(product_states.get(pid),dict) else {}
                previous_best=int(pprev.get("current_best") or 0) or None; historical_low=int(pprev.get("historical_low") or 0) or None; observed=best_price(product_combined_top(pts,results,top_n))
                all_sources_ok = all(t["id"] in results and t["id"] not in pending_targets for t in pts)
                confirmed_now = any(t["id"] in results and t["id"] not in pending_targets for t in pts)
                combined = product_combined_top(pts,self._baseline_offers(product,pts,target_states,results,settings),top_n) if confirmed_now else []
                current = best_price(combined) or previous_best
                events,critical=product_threshold_events(product,previous_best,current,historical_low,settings) if combined else ([],False)
                if events and product.get("notify",True):
                    first=combined[0]
                    threshold_target={"name":product["name"],"source":first.source,"url":first.url,"_product":product}
                    msg=render_threshold_message(settings,threshold_target,combined,events)
                    threshold_events[pid]=(msg,critical,events)
                new_low=min(x for x in [historical_low,current] if x is not None) if (historical_low is not None or current is not None) else None
                pstate=dict(pprev) if isinstance(pprev,dict) else {}; pstate.update({"name":product["name"],"current_best":current or previous_best or 0,"observed_best":observed or 0,"historical_low":new_low or 0,"last_check":now_str(),"health":"OK" if all_sources_ok else "Partial"})
                if pid in changed_products or pid in threshold_events: pstate["last_change_time"]=now_str()
                product_states[pid]=pstate

            state["targets"]=target_states; state["products"]=product_states; state["parser"]="generic_hotline_nuxt+generic_ekatalog_v559"; state["app_version"]=APP_VERSION
            if results: state["last_success"]=now_str(); self.ui_queue.put(("last_success",state["last_success"]))
            if errors: state["last_error"]=compact_error_string(" | ".join(errors.values()),900); state["last_error_time"]=cycle_error_time or now_str(); self.ui_queue.put(("last_error",state["last_error"])); self.ui_queue.put(("last_error_time",state["last_error_time"]))
            else: state["last_error"]=""; state["last_error_time"]=""; self.ui_queue.put(("last_error","—")); self.ui_queue.put(("last_error_time","—"))
            save_state(state)
            clock=datetime.now().strftime('%H:%M'); done_text=self.t(f"{processed_products}/{len(products)} products · {clock}",f"{processed_products}/{len(products)} товарів · {clock}")
            if cancelled:
                # Changes found before Stop are already in the saved baseline, so they must be reported now or never.
                self.update_status(self.t("Stopped","Зупинено")+f" · {done_text}"); log("Check stopped by user")
            elif not results:
                self.update_status(self.t("Error","Помилка")+f" · {self.t(f'0/{len(products)} products',f'0/{len(products)} товарів')} · {clock}")
            else:
                self.update_status((self.t("Partial","Частково") if errors else "OK")+f" · {done_text}")
            if not results:
                self.ui_queue.put(("refresh_products",)); return True

            # Build product-aware notifications. Multiple sources of the SAME product are grouped before optional global digesting.
            outgoing:list[tuple[dict,str,bool]]=[]; toast_lines:list[str]=[]
            compact_mode=bool(settings.get("telegram_compact_mode",True))
            for product in products:
                pid=product["id"]; parts=[]; critical=False
                parts.extend(msg for _target,msg,_critical in source_events.get(pid,[]))
                if pid in threshold_events:
                    tm,tc,_raw_thresholds=threshold_events[pid]; parts.append(tm); critical=critical or tc
                if parts:
                    combined=product_combined_top([t for t in targets if str(t.get("product_id"))==pid],results,int(settings.get("top_n",5) or 5))
                    if compact_mode:
                        raw_thresholds=threshold_events[pid][2] if pid in threshold_events else []
                        msg=render_compact_product_change(product,compact_source_events.get(pid,[]),combined,raw_thresholds,top_limit=5,settings=settings)
                    elif len(parts)>1:
                        body=f"<b>⚡ {tg_escape(product['name'])} — {tr(settings,'grouped update','усі зміни')}</b>\n\n"+"\n\n".join(parts)
                        if combined: body+=f"\n\n<b>💰 {tr(settings, 'Best across sources', 'Найкращі серед усіх джерел')}</b>\n"+_top_html(combined,product_template_set(settings,product))
                        msg=body
                    else: msg=parts[0]
                    outgoing.append((product,msg,critical)); toast_lines.append(product["name"]+(f": {fmt_price(combined[0].price)}" if combined else ""))
            if outgoing:
                if (settings.get("telegram_digest_mode",False) or compact_mode) and len(outgoing)>1:
                    msg,critical=self._build_cycle_digest(outgoing,compact=compact_mode,kind="changes"); meta={"event":"cycle_digest","product":self.t(f"{len(outgoing)} products",f"Товарів: {len(outgoing)}")}
                    self.notify_local(self.t(f"Price changes: {len(outgoing)} products",f"Зміни цін: товарів — {len(outgoing)}"),"\n".join(toast_lines),meta)
                    self.notify_telegram(msg,metadata=meta,critical=critical)
                else:
                    for product,msg,critical in outgoing:
                        meta={"product":product["name"],"event":"change"};
                        self.notify_local(f"{product['name']} — {tr(settings, 'changes', 'зміни')}",compact_error_string(tg_plain(msg),950),meta)
                        self.notify_telegram(msg,metadata=meta,critical=critical)
            initials=[]; reported={product["id"] for product,_msg,_critical in outgoing}
            if settings.get("telegram_notify_initial",True):
                for product in products:
                    if product["id"] in reported or not initial_events.get(product["id"]): continue
                    product_targets=[t for t in targets if str(t.get("product_id"))==product["id"] and t["id"] in results and product.get("notify",True) and t.get("notify",True)]
                    initials.append((product,render_grouped_product_check_message(settings,product,product_targets,results,mode="initial"),False))
            if initials:
                if settings.get("telegram_digest_mode",False) and len(initials)>1:
                    msg,_=self._build_cycle_digest(initials,kind="initial"); self.notify_telegram(msg,metadata={"event":"initial_digest"})
                else:
                    for product,msg,_ in initials:self.notify_telegram(msg,metadata={"product":product["name"],"event":"initial"})
            elif not outgoing and not cancelled and settings.get("telegram_notify_every_check",False):
                if settings.get("telegram_skip_unchanged",True): log("Telegram skipped: all due product TOP/prices unchanged"); self._record_notification("Telegram","skipped: unchanged","",{"event":"unchanged"}); self.ui_queue.put(("telegram_status",self.t("Telegram skipped: prices unchanged ✅","Telegram пропущено: ціни не змінилися ✅")))
                else:
                    checks=[]
                    for product in products:
                        product_targets=[t for t in targets if str(t.get("product_id"))==product["id"] and t["id"] in results and product.get("notify",True) and t.get("notify",True)]
                        if not product_targets: continue
                        msg=render_grouped_product_check_message(settings,product,product_targets,results,mode="check"); checks.append((product,msg,False))
                    if settings.get("telegram_digest_mode",False) and len(checks)>1:
                        msg,_=self._build_cycle_digest(checks,kind="check");self.notify_telegram(msg,metadata={"event":"check_digest"})
                    else:
                        for product,msg,_ in checks:self.notify_telegram(msg,metadata={"product":product["name"],"event":"check"})
            self.flush_quiet_queue()
            self.ui_queue.put(("refresh_products",))
            return True
        finally:
            self.check_lock.release()

    @staticmethod
    def _active_products(st: dict) -> dict[str, dict]:
        """Enabled products that have at least one enabled source."""
        with_source={str(t.get("product_id")) for t in st.get("targets",[]) if isinstance(t,dict) and t.get("enabled",True)}
        products=[normalize_product(p) for p in st.get("products",[]) if isinstance(p,dict) and p.get("enabled",True)]
        return {p["id"]:p for p in products if p["id"] in with_source}

    def worker(self):
        # Per-product scheduler. Blank product interval inherits the global interval.
        st=self.current_settings(); now=time.monotonic(); startup=bool(st.get("run_update_on_startup",True))
        self.product_due={pid:(now if startup else now+product_interval_seconds(p,st)) for pid,p in self._active_products(st).items()}
        log("Startup check enabled: due products will run immediately" if startup else "Startup check disabled: per-product schedules initialized")
        self.update_status(startup_status(st))
        while not self.stop_event.is_set():
            try: wait=self._worker_step()
            except Exception as e:
                # This thread is the monitoring itself: it must survive any single failure.
                log(f"Scheduler error, trying again in 30 s: {e}\n{traceback.format_exc()}"); wait=30.0
            self.wake_event.wait(timeout=wait); self.wake_event.clear()

    def _worker_step(self) -> float:
        """Run whatever is due. Returns the number of seconds until the next look at the schedule."""
        st=self.current_settings(); pmap=self._active_products(st); now=time.monotonic()
        with self.schedule_lock:
            force_all=self.force_check; self.force_check=False; forced=set(self.force_product_ids); self.force_product_ids.clear(); reschedule=self.reschedule; self.reschedule=False
            for pid in list(self.product_due):
                if pid not in pmap:self.product_due.pop(pid,None)
            for pid,p in pmap.items():
                fresh=now+product_interval_seconds(p,st); self.product_due.setdefault(pid,fresh)
                # Saving settings may bring a check closer but never postpones it.
                if reschedule: self.product_due[pid]=min(self.product_due[pid],fresh)
            due=set(pmap) if force_all else {pid for pid,t in self.product_due.items() if t<=now}|(forced & set(pmap))
            self.check_cancel_event.clear(); self.check_running=bool(due)
        if due:
            retry_in:Optional[float]=None
            try:
                with browser_cycle(): ran=self.check_once(due)
                if ran: self._check_failures=0
                else: retry_in=15.0  # a backup or restore is in progress
            except Exception as e:
                self._check_failures+=1; retry_in=min(60.0*2**min(self._check_failures-1,5),1800.0)
                err=compact_error_string(str(e),260); log(f"Check failed, next try in {retry_in:.0f} s: {type(e).__name__}: {e}\n{traceback.format_exc()}")
                self.update_status(self.t(f"Error · next try in {retry_in/60:.0f} min",f"Помилка · наступна спроба за {retry_in/60:.0f} хв")); self.ui_queue.put(("last_error",err)); self.ui_queue.put(("last_error_time",now_str()))
            finally:
                with self.schedule_lock: self.check_running=False
            now=time.monotonic(); st=self.current_settings(); pmap=self._active_products(st)
            for pid in due:
                if pid in pmap:self.product_due[pid]=now+(retry_in if retry_in is not None else product_interval_seconds(pmap[pid],st))
        if self.product_due:
            earliest=min(self.product_due.values()); self.next_check_ts=time.time()+max(0.0,earliest-time.monotonic()); wait=max(0.1,min(5.0,earliest-time.monotonic()))
        else:
            self.next_check_ts=None; wait=5.0
        self.ui_queue.put(("next_check",self.next_check_ts))
        return wait

    def start_tray(self):
        try: self.icon.run()
        except Exception as e: log(f"Tray icon failed: {e}\n{traceback.format_exc()}")

    # ---------------- GUI product/source editor ----------------
    def _products_by_id(self) -> dict[str, dict]:
        return {str(p.get("id")): p for p in self.products_data if isinstance(p, dict) and p.get("id")}

    def _product_targets(self, product_id: str) -> list[dict]:
        return [t for t in self.targets_data if str(t.get("product_id")) == str(product_id)]

    def _selected_product(self) -> Optional[dict]:
        ui = getattr(self, "ui", None)
        pid = str(ui.detail_pid or "") if ui is not None else ""
        for p in self.products_data:
            if str(p.get("id")) == pid:
                return p
        return None

    # Compatibility alias: old handlers call _selected_target/ui_edit_target.
    def _selected_target(self) -> Optional[dict]:
        p = self._selected_product()
        if not p:
            return None
        srcs = self._product_targets(str(p.get("id")))
        return srcs[0] if srcs else None

    def _product_runtime_summary(self, product: dict, state: Optional[dict] = None) -> tuple[str, str, str]:
        state = state if isinstance(state, dict) else load_state()
        tstates = state.get("targets") if isinstance(state.get("targets"), dict) else {}
        best: Optional[int] = None
        health_parts: list[str] = []
        for t in self._product_targets(str(product.get("id"))):
            label = source_short(str(t.get("source", "")))
            st = tstates.get(str(t.get("id")), {}) if isinstance(tstates, dict) else {}
            offers = self._load_target_old(st if isinstance(st, dict) else {}, str(t.get("source", "")))
            if offers:
                v = best_price(offers)
                if v is not None:
                    best = v if best is None else min(best, v)
            err = str(st.get("last_error") or "") if isinstance(st, dict) else ""
            health_state = str(st.get("health") or "") if isinstance(st, dict) else ""
            last_ok = str(st.get("last_success") or "") if isinstance(st, dict) else ""
            hhmm = ""
            if last_ok:
                try: hhmm = datetime.strptime(last_ok, "%Y-%m-%d %H:%M:%S %z").strftime("%H:%M")
                except Exception: hhmm = ""
            marker = "⚠" if err or health_state == "Error" else ("⏳" if health_state == "Pending confirmation" else ("✓" if last_ok or offers else "—"))
            health_parts.append(f"{label}{marker}{hhmm}")
        pstate = (state.get("products") or {}).get(str(product.get("id")), {}) if isinstance(state.get("products"), dict) else {}
        changed = str(pstate.get("last_change_time") or "") if isinstance(pstate, dict) else ""
        return (fmt_price(best) if best else "—", " ".join(health_parts) or "—", changed)

    def refresh_targets_tree(self):
        if getattr(self, "ui", None) is not None:
            self.ui.refresh_products()
            return
        if self.targets_tree is None:
            return
        for iid in self.targets_tree.get_children():
            self.targets_tree.delete(iid)
        search = str(self.product_search_var.get() if getattr(self, "product_search_var", None) is not None else "").strip().lower()
        all_folders = getattr(self, "all_folders_label", self.t("All folders", "Усі папки"))
        folder_filter = str(self.product_folder_var.get() if getattr(self, "product_folder_var", None) is not None else all_folders)
        only_changed = bool(self.filter_changed_var.get()) if getattr(self, "filter_changed_var", None) is not None else False
        errors_only = bool(self.filter_errors_var.get()) if getattr(self, "filter_errors_var", None) is not None else False
        runtime_state = load_state()
        for raw in self.products_data:
            p = normalize_product(raw)
            srcs = self._product_targets(p["id"])
            source_names = " + ".join(source_label(str(t.get("source", ""))) for t in srcs) or "—"
            best, health, changed = self._product_runtime_summary(p, runtime_state)
            hay = " ".join([p["name"], p.get("folder", ""), " ".join(p.get("tags", [])), source_names]).lower()
            if search and search not in hay:
                continue
            if folder_filter and folder_filter != all_folders and p.get("folder", "") != folder_filter:
                continue
            if only_changed:
                if not changed:
                    continue
                try:
                    changed_dt = datetime.strptime(changed, "%Y-%m-%d %H:%M:%S %z")
                    if (datetime.now().astimezone() - changed_dt).total_seconds() > 24 * 3600:
                        continue
                except Exception:
                    pass
            if errors_only and "⚠" not in health:
                continue
            interval = p.get("interval_minutes")
            interval_text = f"{float(interval):g}m" if interval not in (None, "", 0) else self.t("Default", "Типовий")
            tags = ", ".join(p.get("tags", []))
            self.targets_tree.insert("", "end", iid=p["id"], values=(
                "✓" if p.get("enabled", True) else "—",
                "✓" if p.get("notify", True) else "—",
                p["name"], source_names, best, health, interval_text,
                (p.get("folder", "") + (" · " if p.get("folder") and tags else "") + tags) or "—",
            ))
        if getattr(self, "product_folder_combo", None) is not None:
            folders = sorted({str(p.get("folder") or "") for p in self.products_data if str(p.get("folder") or "").strip()})
            self.product_folder_combo.configure(values=[all_folders, *folders])

    def _ensure_product_for_name(self, name: str) -> dict:
        key = product_name_key(name)
        for p in self.products_data:
            if product_name_key(str(p.get("name", ""))) == key:
                return p
        item = normalize_product({"id": product_id_for_name(name), "name": name, "enabled": True, "notify": True}, name)
        existing_ids = {str(p.get("id")) for p in self.products_data}
        if item["id"] in existing_ids:
            item["id"] = "p_" + hashlib.sha1(f"{name}:{time.time_ns()}".encode()).hexdigest()[:14]
        self.products_data.append(item)
        return item

    def _entry_replace_selection(self, entry, text: str) -> None:
        """Insert text at the caret, replacing the current selection if any."""
        try:
            if entry.selection_present():
                first = entry.index("sel.first")
                entry.delete("sel.first", "sel.last")
                entry.icursor(first)
        except Exception:
            pass
        try:
            entry.insert("insert", text)
        except Exception:
            # Defensive fallback for ttk.Entry implementations that do not
            # accept the symbolic insert index in some themes.
            entry.insert(entry.index(tk.INSERT), text)

    def _bind_entry_edit_actions(self, entry) -> None:
        """Give an Entry predictable Windows Cut/Copy/Paste/Select-All behavior."""
        if tk is None:
            return

        def _copy(_event=None):
            try:
                if entry.selection_present():
                    text = entry.selection_get()
                    self.root.clipboard_clear()
                    self.root.clipboard_append(text)
            except Exception:
                pass
            return "break"

        def _cut(_event=None):
            try:
                if entry.selection_present():
                    text = entry.selection_get()
                    self.root.clipboard_clear()
                    self.root.clipboard_append(text)
                    entry.delete("sel.first", "sel.last")
            except Exception:
                pass
            return "break"

        def _paste(_event=None):
            try:
                text = self.root.clipboard_get()
            except Exception:
                return "break"
            if text is None:
                return "break"
            self._entry_replace_selection(entry, str(text))
            return "break"

        def _select_all(_event=None):
            try:
                entry.selection_range(0, "end")
                entry.icursor("end")
            except Exception:
                pass
            return "break"

        # Bind both lower/upper variants because Tk's Control-key matching can
        # differ with keyboard layout/Caps Lock. Shift+Insert is a common
        # Windows fallback and is especially useful with non-English layouts.
        for seq in ("<Control-v>", "<Control-V>", "<Shift-Insert>"):
            entry.bind(seq, _paste, add="+")
        for seq in ("<Control-c>", "<Control-C>"):
            entry.bind(seq, _copy, add="+")
        for seq in ("<Control-x>", "<Control-X>"):
            entry.bind(seq, _cut, add="+")
        for seq in ("<Control-a>", "<Control-A>"):
            entry.bind(seq, _select_all, add="+")

        def _context(event):
            menu = tk.Menu(entry, tearoff=0)
            menu.add_command(label=self.t("Cut","Вирізати"), command=_cut)
            menu.add_command(label=self.t("Copy","Копіювати"), command=_copy)
            menu.add_command(label=self.t("Paste","Вставити"), command=_paste)
            menu.add_separator()
            menu.add_command(label=self.t("Select all","Вибрати все"), command=_select_all)
            try:
                # Put the insertion cursor where the user opened the menu.
                entry.icursor(entry.index(f"@{event.x}"))
            except Exception:
                pass
            try:
                menu.tk_popup(event.x_root, event.y_root)
            finally:
                try:
                    menu.grab_release()
                except Exception:
                    pass

        entry.bind("<Button-3>", _context, add="+")

    def ui_add_target(self):
        try:
            url = str(self.new_target_url_var.get() if self.new_target_url_var is not None else "").strip()
            if not url and simpledialog:
                url = self.ask_text(self.t("Paste a Hotline.ua or E-Katalog product URL:", "Встав URL товару з Hotline.ua або E-Katalog:"), title=self.t("Add source", "Додати джерело"), parent=self.root) or ""
            if not url:
                return
            source = detect_source(url); url = normalize_url(url)
            if any(normalize_url(str(t.get("url", ""))) == url for t in self.targets_data):
                raise ValueError(self.t("This link has already been added", "Це посилання вже додане"))
            # One product is always selected, so ask only when the link could be its missing second site.
            product = self._selected_product()
            if product is not None and any(str(t.get("source")) == source for t in self._product_targets(str(product.get("id")))):
                product = None
            if product is not None and messagebox:
                attach = self.ask_yes_no(self.t(f"Add {source_label(source)} as a source of the selected product:\n\n{product.get('name')}?\n\nNo creates a separate product.", f"Додати {source_label(source)} як джерело до вибраного товару:\n\n{product.get('name')}?\n\n«Ні» створить окремий товар."), parent=self.root)
                if not attach:
                    product = None
            if product is None:
                derived = derive_target_name(url)
                # Auto-group exact/safely normalized names (especially CSV/imported pairs).
                product = next((p for p in self.products_data if product_name_key(str(p.get("name", ""))) == product_name_key(derived)), None)
                if product is None:
                    product = self._ensure_product_for_name(derived)
            item = normalize_target({
                "enabled": True, "notify": True, "name": product["name"], "url": url,
                "source": source, "product_id": product["id"],
            })
            item["product_id"] = product["id"]
            self.targets_data.append(item)
            if self.new_target_url_var is not None:
                self.new_target_url_var.set("")
            self.refresh_targets_tree(); self.mark_settings_dirty()
            if self.targets_tree is not None:
                self.targets_tree.selection_set(product["id"]); self.targets_tree.see(product["id"])
        except Exception as e:
            self.show_message(self.t(f"Could not add source: {e}", f"Не вдалося додати джерело: {e}"), parent=self.root)

    def ui_edit_target(self):
        self.ui_edit_product()

    def ui_edit_product(self):
        product = self._selected_product()
        if not product:
            self.show_message(self.t("Select a product in the list.", "Вибери товар у списку."), parent=self.root)
            return
        win = tk.Toplevel(self.root); win.title(self.t("Product settings","Налаштування товару")); win.transient(self.root); set_tk_window_icon(win)
        frm = ttk.Frame(win, padding=12); frm.pack(fill="x", expand=False)
        vars_: dict[str, object] = {
            "name": tk.StringVar(value=product.get("name", "")),
            "folder": tk.StringVar(value=product.get("folder", "")),
            "tags": tk.StringVar(value=", ".join(product.get("tags", []))),
            "interval": tk.StringVar(value="" if product.get("interval_minutes") in (None, "") else str(product.get("interval_minutes"))),
            "target": tk.StringVar(value="" if not product.get("target_price") else str(product.get("target_price"))),
            "drop_abs": tk.StringVar(value=str(product.get("notify_drop_abs") or 0)),
            "drop_pct": tk.StringVar(value=str(product.get("notify_drop_percent") or 0)),
            "new_low": tk.BooleanVar(value=bool(product.get("notify_new_low", True))),
            "confirm": tk.StringVar(value=str(product.get("confirm_top_checks") or 2)),
            "anomaly": tk.StringVar(value=f"{float(normalize_product(product)['anomaly_percent']):g}"),
            "verify": tk.BooleanVar(value=bool(product.get("verify_suspicious", True))),
            "verify_delay": tk.StringVar(value=str(product.get("verification_delay_seconds") or 30)),
            "template": tk.StringVar(value=str(product.get("template_version") or "")),
        }
        rows = [
            (self.t("Product name","Назва товару"), "name"), (self.t("Folder","Папка"), "folder"), (self.t("Tags (comma separated)","Теги (через кому)"), "tags"),
            (self.t("Interval, min (blank = global)","Інтервал, хв (порожньо = загальний)"), "interval"), (self.t("Target price, UAH","Цільова ціна, грн"), "target"),
            (self.t("Notify if drop ≥ UAH","Сповістити при падінні ≥ грн"), "drop_abs"), (self.t("Notify if drop ≥ %","Сповістити при падінні ≥ %"), "drop_pct"),
            (self.t("Confirm TOP changes, checks","Підтвердження зміни TOP, перевірок"), "confirm"), (self.t("Anomaly protection, % (0 = Off)","Захист від аномалій, % (0 = вимк.)"), "anomaly"),
            (self.t("Suspicious re-check delay, sec","Повторна підозріла перевірка, с"), "verify_delay"),
        ]
        for r,(label,key) in enumerate(rows):
            ttk.Label(frm,text=label).grid(row=r,column=0,sticky="w",pady=5)
            ttk.Entry(frm,textvariable=vars_[key]).grid(row=r,column=1,sticky="ew",padx=(12,0),pady=5)
        rr=len(rows)
        ttk.Checkbutton(frm,text=self.t("Notify on new historical minimum","Сповіщати про новий історичний мінімум"),variable=vars_["new_low"]).grid(row=rr,column=0,columnspan=2,sticky="w",pady=(8,2)); rr+=1
        ttk.Checkbutton(frm,text=self.t("Auto re-check suspicious price changes","Автоматично перевіряти підозрілі зміни"),variable=vars_["verify"]).grid(row=rr,column=0,columnspan=2,sticky="w",pady=2); rr+=1
        versions = [""] + [str(x.get("path") and Path(x["path"]).name or "") for x in list_telegram_template_versions()]
        ttk.Label(frm,text=self.t("Telegram template version","Версія шаблону Telegram")).grid(row=rr,column=0,sticky="w",pady=5)
        ttk.Combobox(frm,textvariable=vars_["template"],values=versions,state="readonly").grid(row=rr,column=1,sticky="ew",padx=(12,0),pady=5); rr+=1
        ttk.Label(frm,text=self.t("Blank template = global active templates. Saved template versions can be selected per product.","Порожнє поле = активні загальні шаблони. Для товару можна вибрати збережену версію."),foreground="#666",wraplength=560).grid(row=rr,column=0,columnspan=2,sticky="w",pady=(2,8)); rr+=1
        frm.columnconfigure(1,weight=1)
        def save_product():
            try:
                raw = dict(product)
                raw.update({
                    "name": str(vars_["name"].get()).strip(), "folder": str(vars_["folder"].get()).strip(),
                    "tags": str(vars_["tags"].get()), "interval_minutes": str(vars_["interval"].get()).strip() or None,
                    "target_price": str(vars_["target"].get()).strip() or None, "notify_drop_abs": str(vars_["drop_abs"].get()).strip() or 0,
                    "notify_drop_percent": str(vars_["drop_pct"].get()).replace(",", ".").strip() or 0,
                    "notify_new_low": bool(vars_["new_low"].get()), "confirm_top_checks": str(vars_["confirm"].get()).strip(),
                    "anomaly_percent": str(vars_["anomaly"].get()).replace(",", ".").strip(), "verify_suspicious": bool(vars_["verify"].get()),
                    "verification_delay_seconds": str(vars_["verify_delay"].get()).strip(), "template_version": str(vars_["template"].get()).strip(),
                })
                normalized = normalize_product(raw, str(raw.get("name") or "Product"))
                product.clear(); product.update(normalized)
                for t in self._product_targets(product["id"]): t["name"] = product["name"]
                self.refresh_targets_tree(); self.mark_settings_dirty(); win.destroy()
            except Exception as e:
                self.show_message(self.t(f"Could not save product: {e}", f"Не вдалося зберегти товар: {e}"), parent=win)
        btn=ttk.Frame(frm); btn.grid(row=rr,column=0,columnspan=2,sticky="ew",pady=(14,0)); ttk.Button(btn,text=self.t("Cancel","Скасувати"),command=win.destroy).pack(side="right"); ttk.Button(btn,text=self.t("Save product","Зберегти товар"),command=save_product).pack(side="right",padx=(0,8))
        win.update_idletasks()
        win.geometry(f"{max(ui_px(680), win.winfo_reqwidth())}x{min(max(win.winfo_reqheight(), ui_px(420)), max(ui_px(420), win.winfo_screenheight() - 100))}")
        win.resizable(False, False)
        try: win.grab_set()
        except Exception: pass

    def ui_toggle_target(self):
        p = self._selected_product()
        if not p: return
        p["enabled"] = not bool(p.get("enabled", True)); self.refresh_targets_tree(); self.mark_settings_dirty()
        if self.targets_tree is not None: self.targets_tree.selection_set(str(p.get("id")))

    def ui_toggle_target_notify(self):
        p = self._selected_product()
        if not p: return
        p["notify"] = not bool(p.get("notify", True)); self.refresh_targets_tree(); self.mark_settings_dirty()
        if self.targets_tree is not None: self.targets_tree.selection_set(str(p.get("id")))

    def ui_check_selected_product(self):
        """Queue an immediate check for the selected product only.

        Manual product checks should use the catalog currently visible in the UI,
        even when Product/Source edits have not been persisted to disk yet.  The
        old implementation only queued an id against ``self.settings`` and could
        therefore look like a no-op after unsaved catalog edits.
        """
        p = self._selected_product()
        if not p:
            if messagebox:
                self.show_message(self.t("Select a product first.", "Спочатку вибери товар."), parent=self.root)
            return
        if not bool(p.get("enabled", True)):
            if messagebox:
                self.show_message(self.t("This product is disabled. Enable it before checking.", "Цей товар вимкнено. Увімкни його перед перевіркою."), parent=self.root)
            return
        pid = str(p.get("id") or "")
        if not pid:
            return
        enabled_sources = [t for t in self._product_targets(pid) if bool(t.get("enabled", True))]
        if not enabled_sources:
            if messagebox:
                self.show_message(self.t("This product has no enabled sources.", "Цей товар не має увімкнених джерел."), parent=self.root)
            return

        # Keep the in-memory runtime catalog in sync with the editor.  This is
        # intentionally not a disk Save; the normal Save settings button still
        # controls persistence.
        with self.settings_lock:
            self.settings["products"] = [dict(x) for x in self.products_data]
            self.settings["targets"] = [dict(x) for x in self.targets_data]

        with self.schedule_lock:
            self.force_product_ids.add(pid)
        name = str(p.get("name") or "Product")
        self.update_status(self.t(f"Queued manual check · {name}", f"У черзі на перевірку · {name}"))
        log(f"Manual product check queued: {name} ({pid}); enabled_sources={len(enabled_sources)}")
        self.wake_event.set()

    def ui_manage_sources(self):
        p = self._selected_product()
        if not p:
            self.show_message(self.t("Select a product.","Вибери товар."),parent=self.root)
            return
        win=tk.Toplevel(self.root); win.title(f"{self.t('Sources','Джерела')} — {p.get('name')}"); win.geometry(f"{ui_px(820)}x{ui_px(420)}"); win.transient(self.root); set_tk_window_icon(win)
        frame=ttk.Frame(win,padding=10); frame.pack(fill="both",expand=True)
        tree=ttk.Treeview(frame,columns=("on","notify","source","health","last","url"),show="headings",height=10,selectmode="browse")
        for c,txt,w in (("on",self.t("On","Увімк."),45),("notify",self.t("Notify","Сповіщ."),58),("source",self.t("Source","Джерело"),110),("health",self.t("Health","Стан"),90),("last",self.t("Last success","Останній успіх"),205),("url","URL",360)):
            tree.heading(c,text=txt); tree.column(c,width=w,stretch=(c=="url"))
        tree.pack(fill="both",expand=True)
        def refresh():
            for i in tree.get_children(): tree.delete(i)
            state=load_state(); ts=state.get("targets") if isinstance(state.get("targets"),dict) else {}
            for t in self._product_targets(p["id"]):
                st=ts.get(str(t.get("id")),{}) if isinstance(ts,dict) else {}
                health=(str(st.get("health") or "") if isinstance(st,dict) else "") or ("Error" if isinstance(st,dict) and st.get("last_error") else ("OK" if isinstance(st,dict) and st.get("last_success") else "—"))
                tree.insert("","end",iid=str(t.get("id")),values=(self.t("Yes","Так") if t.get("enabled",True) else "—",self.t("Yes","Так") if t.get("notify",True) else "—",source_label(str(t.get("source",""))),health,(st.get("last_success","") if isinstance(st,dict) else ""),t.get("url","")))
        def selected():
            sel=tree.selection(); tid=sel[0] if sel else ""; return next((t for t in self.targets_data if str(t.get("id"))==tid),None)
        def add():
            url=self.ask_text(self.t("Hotline.ua or E-Katalog URL:","URL Hotline.ua або E-Katalog:"),parent=win)
            if not url:return
            try:
                url=normalize_url(url); source=detect_source(url)
                if any(normalize_url(str(t.get("url","")))==url for t in self.targets_data): raise ValueError(self.t("This link has already been added", "Це посилання вже додане"))
                t=normalize_target({"name":p["name"],"url":url,"source":source,"enabled":True,"notify":True,"product_id":p["id"]}); t["product_id"]=p["id"]; self.targets_data.append(t); refresh(); self.refresh_targets_tree(); self.mark_settings_dirty()
            except Exception as e:
                self.show_message(self.t(f"Could not add source: {e}",f"Не вдалося додати джерело: {e}"),parent=win)
        def toggle():
            t=selected();
            if t: t["enabled"]=not bool(t.get("enabled",True)); refresh(); self.refresh_targets_tree(); self.mark_settings_dirty()
        def toggle_notify():
            t=selected();
            if t: t["notify"]=not bool(t.get("notify",True)); refresh(); self.refresh_targets_tree(); self.mark_settings_dirty()
        def edit():
            t=selected();
            if not t:return
            url=self.ask_text(self.t("Source URL:","URL джерела:"),initialvalue=t.get("url",""),parent=win)
            if not url:return
            try:
                url=normalize_url(url); source=detect_source(url); old=t.get("url")
                if any(x is not t and normalize_url(str(x.get("url","")))==url for x in self.targets_data): raise ValueError(self.t("This link has already been added", "Це посилання вже додане"))
                t["url"]=url; t["source"]=source
                if normalize_url(str(old))!=url: t["id"]=target_id_for_url(url)
                refresh(); self.refresh_targets_tree(); self.mark_settings_dirty()
            except Exception as e:
                self.show_message(self.t(f"Could not update source: {e}",f"Не вдалося оновити джерело: {e}"),parent=win)
        def remove():
            t=selected();
            if not t:return
            if not self.ask_yes_no(self.t("Remove the selected source?","Видалити вибране джерело?"),parent=win):return
            self.targets_data=[x for x in self.targets_data if x is not t]; refresh(); self.refresh_targets_tree(); self.mark_settings_dirty()
        def open_():
            t=selected();
            if t:webbrowser.open(str(t.get("url","")))

        def show_source_actions_menu(event):
            """Right-click source actions mirror the buttons below the table."""
            row_id = tree.identify_row(event.y)
            if row_id:
                tree.selection_set(row_id)
                tree.focus(row_id)
            t = selected()
            menu = tk.Menu(tree, tearoff=0)
            menu.add_command(label=self.t("Add source","Додати джерело"), command=add)
            if t:
                menu.add_separator()
                menu.add_command(label=self.t("Disable","Вимкнути") if t.get("enabled", True) else self.t("Enable","Увімкнути"), command=toggle)
                menu.add_command(label=self.t("Notifications Off","Вимкнути сповіщення") if t.get("notify", True) else self.t("Notifications On","Увімкнути сповіщення"), command=toggle_notify)
                menu.add_command(label=self.t("Edit URL","Змінити URL"), command=edit)
                menu.add_command(label=self.t("Open","Відкрити"), command=open_)
                menu.add_separator()
                menu.add_command(label=self.t("Remove source","Видалити джерело"), command=remove)
            try:
                menu.tk_popup(event.x_root, event.y_root)
            finally:
                try: menu.grab_release()
                except Exception: pass

        tree.bind("<Button-3>", show_source_actions_menu, add="+")
        b=ttk.Frame(frame); b.pack(fill="x",pady=(8,0)); ttk.Button(b,text=self.t("Add source","Додати джерело"),command=add).pack(side="left"); ttk.Button(b,text=self.t("Enable / Disable","Увімкнути / вимкнути"),command=toggle).pack(side="left",padx=(6,0)); ttk.Button(b,text=self.t("Notify On / Off","Сповіщення On / Off"),command=toggle_notify).pack(side="left",padx=(6,0)); ttk.Button(b,text=self.t("Edit URL","Змінити URL"),command=edit).pack(side="left",padx=(6,0)); ttk.Button(b,text=self.t("Remove","Видалити"),command=remove).pack(side="left",padx=(6,0)); ttk.Button(b,text=self.t("Open","Відкрити"),command=open_).pack(side="left",padx=(6,0)); ttk.Button(b,text=self.t("Close","Закрити"),command=win.destroy).pack(side="right")
        refresh()

    def show_target_actions_menu(self, event):
        """Right click in the product list."""
        row_id = self.targets_tree.identify_row(event.y) if self.targets_tree is not None else ""
        if not row_id:
            return
        self.targets_tree.selection_set(row_id)
        menu = self.product_menu(self.targets_tree)
        try:
            menu.tk_popup(event.x_root, event.y_root)
        finally:
            menu.grab_release()

    def product_menu(self, parent):
        """Everything that can be done with the selected product."""
        p = self._selected_product() or {}
        menu = tk.Menu(parent, tearoff=0)
        menu.add_command(label=self.t("Check this product now", "Перевірити цей товар зараз"), command=self.ui_check_selected_product)
        menu.add_command(label=self.t("Open in browser", "Відкрити в браузері"), command=self.ui_open_target)
        menu.add_separator()
        menu.add_command(label=self.t("Edit product…", "Редагувати товар…"), command=self.ui_edit_product)
        menu.add_command(label=self.t("Links to shops…", "Посилання на сайти…"), command=self.ui_manage_sources)
        menu.add_command(label=self.t("Price history…", "Історія цін…"), command=self.ui_open_history)
        menu.add_separator()
        menu.add_command(label=self.t("Pause checks", "Призупинити перевірки") if p.get("enabled", True) else self.t("Resume checks", "Відновити перевірки"), command=self.ui_toggle_target)
        menu.add_command(label=self.t("Turn alerts off", "Вимкнути сповіщення") if p.get("notify", True) else self.t("Turn alerts on", "Увімкнути сповіщення"), command=self.ui_toggle_target_notify)
        menu.add_separator()
        menu.add_command(label=self.t("Remove product…", "Видалити товар…"), command=self.ui_remove_target)
        return menu

    @staticmethod
    def _csv_bool(value: str, default: bool = True) -> bool:
        text = str(value or "").strip().lower()
        if not text:
            return default
        if text in {"1", "true", "yes", "y", "on", "enabled", "enable", "так", "+", "✓"}:
            return True
        if text in {"0", "false", "no", "n", "off", "disabled", "disable", "ні", "-", "—"}:
            return False
        return default

    def ui_export_products_csv(self):
        if filedialog is None:
            return
        try:
            path = filedialog.asksaveasfilename(
                parent=self.root,
                title=self.t("Export product list", "Експорт списку товарів"),
                defaultextension=".csv",
                filetypes=[(self.t("CSV files", "Файли CSV"), "*.csv"), (self.t("All files", "Усі файли"), "*.*")],
                initialfile="price-monitor-products.csv",
            )
            if not path:
                return
            rows = normalize_targets(self.targets_data)
            pmap = self._products_by_id()
            with open(path, "w", encoding="utf-8-sig", newline="") as f:
                w = csv.writer(f, delimiter=",")
                w.writerow(["On", "Product", "URL"])
                for t in rows:
                    p = pmap.get(str(t.get("product_id")), {})
                    enabled = bool(p.get("enabled", True)) and bool(t.get("enabled", True))
                    w.writerow(["On" if enabled else "Off", csv_safe(p.get("name") or t.get("name", "")), t.get("url", "")])
            log(f"Products exported to CSV: {path}; rows={len(rows)}")
            self.show_message(self.t(f"Exported product links: {len(rows)}.", f"Експортовано посилань на товари: {len(rows)}."), parent=self.root)
        except Exception as e:
            self.show_message(self.t(f"CSV export failed: {e}", f"Помилка експорту CSV: {e}"), parent=self.root)

    def _read_products_csv(self, path: Path) -> list[tuple[str, str, bool]]:
        """Rows of a product CSV as (url, product name, enabled)."""
        data = Path(path).read_bytes()
        if data.startswith((b"\xff\xfe", b"\xfe\xff")):
            text = data.decode("utf-16")
        else:
            try: text = data.decode("utf-8-sig")
            except UnicodeDecodeError: text = data.decode("cp1251", errors="replace")  # Excel "CSV" on Ukrainian Windows
        if not text.strip():
            raise ValueError(self.t("The CSV file is empty", "Файл CSV порожній"))
        header = text.lstrip().splitlines()[0]
        delimiter = max(",;\t", key=header.count)
        # StringIO, not splitlines(): a quoted field may contain a line break.
        reader = csv.DictReader(io.StringIO(text.lstrip(), newline=""), delimiter=delimiter)
        header_map = {str(h or "").strip().lower(): h for h in reader.fieldnames or []}
        url_key = header_map.get("url")
        product_key = header_map.get("product") or header_map.get("name")
        on_key = header_map.get("on") or header_map.get("enabled")
        if not url_key:
            raise ValueError(self.t("The CSV must have a URL column", "У CSV має бути стовпець URL"))
        return [(str(row.get(url_key) or "").strip(),
                 csv_unsafe(str(row.get(product_key) or "").strip()) if product_key else "",
                 self._csv_bool(str(row.get(on_key) or "") if on_key else "", True)) for row in reader]

    def import_product_rows(self, rows: list[tuple[str, str, bool]]) -> tuple[int, int, int]:
        """Merge CSV rows into the product list. Returns (added, updated, skipped)."""
        existing_by_url = {normalize_url(str(t.get("url", ""))): t for t in self.targets_data}
        added = updated = skipped = 0
        touched: dict[str, tuple[dict, list[tuple[dict, bool, bool]]]] = {}
        for raw_url, name, enabled in rows:
            if not raw_url:
                skipped += 1
                continue
            try:
                url = normalize_url(raw_url)
                source = detect_source(url)  # Source is intentionally auto-detected; CSV column is not needed.
                product = self._ensure_product_for_name(name or derive_target_name(url))
            except Exception as e:
                log(f"CSV import skipped URL {raw_url!r}: {e}")
                skipped += 1
                continue
            target = existing_by_url.get(url)
            is_new = target is None
            if is_new:
                target = normalize_target({"enabled": True, "notify": True, "name": product["name"], "url": url, "source": source, "product_id": product["id"]})
                self.targets_data.append(target); existing_by_url[url] = target; added += 1
            else:
                # Keep the id: the price history and the last known prices are stored under it.
                target["name"] = product["name"]; target["product_id"] = product["id"]; updated += 1
            touched.setdefault(product["id"], (product, []))[1].append((target, enabled, is_new))
        # "On" is exported per link. All links Off = the product is paused; otherwise it is a per-link switch.
        for product, links in touched.values():
            product["enabled"] = any(enabled for _target, enabled, _new in links)
            if product["enabled"]:
                for target, enabled, _new in links: target["enabled"] = enabled
        return added, updated, skipped

    def ui_import_products_csv(self):
        if filedialog is None:
            return
        try:
            path = filedialog.askopenfilename(
                parent=self.root,
                title=self.t("Import product list", "Імпорт списку товарів"),
                filetypes=[(self.t("CSV files", "Файли CSV"), "*.csv"), (self.t("All files", "Усі файли"), "*.*")],
            )
            if not path:
                return
            added, updated, skipped = self.import_product_rows(self._read_products_csv(Path(path)))
            self.refresh_targets_tree(); self.mark_settings_dirty()
            log(f"Products imported from CSV: {path}; added={added}, updated={updated}, skipped={skipped}")
            self.show_message(self.t(f"Import complete. Added: {added}; updated: {updated}; skipped: {skipped}.", f"Імпорт завершено. Додано: {added}; оновлено: {updated}; пропущено: {skipped}."), parent=self.root)
        except Exception as e:
            self.show_message(self.t(f"CSV import failed: {e}", f"Помилка імпорту CSV: {e}"), parent=self.root)

    def ui_remove_target(self):
        product = self._selected_product()
        if not product: return
        if not self.ask_yes_no(self.t(f"Remove product ‘{product.get('name')}’ and all its sources?", f"Видалити товар «{product.get('name')}» і всі його джерела?"), parent=self.root): return
        pid = str(product.get("id")); self.targets_data = [t for t in self.targets_data if str(t.get("product_id")) != pid]; self.products_data = [p for p in self.products_data if p is not product]
        self.refresh_targets_tree(); self.mark_settings_dirty()

    def ui_open_target(self):
        product = self._selected_product()
        if not product: return
        srcs = [t for t in self._product_targets(str(product.get("id"))) if t.get("enabled", True)] or self._product_targets(str(product.get("id")))
        if srcs: webbrowser.open(str(srcs[0].get("url", "")))

    def ui_checking_settings(self):
        """Edit browser selection, visibility, timeouts and retry behaviour."""
        win = tk.Toplevel(self.root)
        win.title(self.t("Checking method", "Спосіб перевірки"))
        win.transient(self.root)
        set_tk_window_icon(win)
        frm = ttk.Frame(win, padding=12)
        frm.pack(fill="both", expand=True)
        current = dict(getattr(self, "checking_options_data", {}))
        browser_labels = {"Microsoft Edge": "msedge", "Google Chrome": "chrome"}
        reverse_browser = {v: k for k, v in browser_labels.items()}
        vars_ = {
            "browser": tk.StringVar(value=reverse_browser.get(str(current.get("browser_channel", "msedge")), "Microsoft Edge")),
            "visible": tk.BooleanVar(value=not bool(current.get("browser_headless", True))),
            "timeout": tk.StringVar(value=str(current.get("browser_navigation_timeout_seconds", 45))),
            "retries": tk.StringVar(value=str(current.get("source_retry_count", 1))),
            "retry_delay": tk.StringVar(value=str(current.get("source_retry_delay_seconds", 3))),
            "challenge": tk.StringVar(value=str(current.get("challenge_wait_seconds", 35))),
            "ek_wait": tk.StringVar(value=str(current.get("ekatalog_browser_wait_seconds", 8))),
            "ek_more": tk.StringVar(value=str(current.get("ekatalog_browser_load_more_wait_seconds", 7))),
            "ek_clicks": tk.StringVar(value=str(current.get("ekatalog_browser_max_load_more_clicks", 12))),
            "ek_model": tk.StringVar(value=str(current.get("ekatalog_browser_model_timeout_seconds", 55))),
            "debug": tk.BooleanVar(value=bool(current.get("save_debug_html_on_error", True))),
            "light": tk.BooleanVar(value=bool(current.get("browser_light_mode", True))),
        }
        ttk.Label(frm, text=self.t("Controls how source pages are opened and retried. Edge is the recommended default.", "Керує відкриттям сторінок джерел і повторними спробами. Edge — рекомендований варіант."), foreground="#555", wraplength=650).grid(row=0, column=0, columnspan=4, sticky="w", pady=(0, 10))
        rows = (
            (self.t("Browser", "Браузер"), "browser", "combo"),
            (self.t("Page timeout, sec", "Таймаут сторінки, с"), "timeout", "entry"),
            (self.t("Retries after failure (0–3)", "Повторів після помилки (0–3)"), "retries", "entry"),
            (self.t("Delay between retries, sec", "Затримка між повторами, с"), "retry_delay", "entry"),
            (self.t("Hotline verification wait, sec", "Очікування перевірки Hotline, с"), "challenge", "entry"),
            (self.t("E-Katalog initial wait, sec", "Початкове очікування E-Katalog, с"), "ek_wait", "entry"),
            (self.t("E-Katalog load-more wait, sec", "Очікування «показати ще», с"), "ek_more", "entry"),
            (self.t("E-Katalog max load-more clicks", "Макс. натискань «показати ще»"), "ek_clicks", "entry"),
            (self.t("E-Katalog model timeout, sec", "Таймаут моделі E-Katalog, с"), "ek_model", "entry"),
        )
        for idx, (label, key, kind) in enumerate(rows, 1):
            column = 0 if idx <= 5 else 2
            row = idx if idx <= 5 else idx - 5
            ttk.Label(frm, text=label).grid(row=row, column=column, sticky="w", pady=4, padx=(0, 8))
            if kind == "combo":
                ttk.Combobox(frm, textvariable=vars_[key], values=tuple(browser_labels), state="readonly", width=20).grid(row=row, column=column + 1, sticky="ew", pady=4, padx=(0, 16))
            else:
                ttk.Entry(frm, textvariable=vars_[key], width=10).grid(row=row, column=column + 1, sticky="ew", pady=4, padx=(0, 16))
        rr = 6
        ttk.Checkbutton(frm, text=self.t("Show browser window while checking", "Показувати вікно браузера під час перевірки"), variable=vars_["visible"]).grid(row=rr, column=0, columnspan=2, sticky="w", pady=(8, 2))
        ttk.Checkbutton(frm, text=self.t("Save debug HTML/screenshot after errors", "Зберігати debug HTML/скриншот після помилок"), variable=vars_["debug"]).grid(row=rr, column=2, columnspan=2, sticky="w", pady=(8, 2))
        rr += 1
        ttk.Checkbutton(frm, text=self.t("Don't load images (faster, uses less memory and traffic)", "Не завантажувати зображення (швидше, менше пам’яті й трафіку)"), variable=vars_["light"]).grid(row=rr, column=0, columnspan=4, sticky="w", pady=(2, 2))
        rr += 1
        ttk.Label(frm, text=self.t("Visible mode helps diagnose anti-bot pages. Retries apply to each Hotline/E-Katalog source independently.", "Видимий режим допомагає діагностувати anti-bot сторінки. Повтори застосовуються до кожного джерела окремо."), foreground="#666", wraplength=650).grid(row=rr, column=0, columnspan=4, sticky="w", pady=(4, 10))
        rr += 1
        frm.columnconfigure(1, weight=1)
        frm.columnconfigure(3, weight=1)

        def apply_options():
            try:
                parsed = {
                    "browser_channel": browser_labels[str(vars_["browser"].get())],
                    "browser_headless": not bool(vars_["visible"].get()),
                    "browser_navigation_timeout_seconds": max(15, min(float(str(vars_["timeout"].get()).replace(",", ".")), 180)),
                    "source_retry_count": max(0, min(int(vars_["retries"].get()), 3)),
                    "source_retry_delay_seconds": max(0.5, min(float(str(vars_["retry_delay"].get()).replace(",", ".")), 30)),
                    "challenge_wait_seconds": max(5, min(float(str(vars_["challenge"].get()).replace(",", ".")), 90)),
                    "ekatalog_browser_wait_seconds": max(2, min(float(str(vars_["ek_wait"].get()).replace(",", ".")), 60)),
                    "ekatalog_browser_load_more_wait_seconds": max(1.5, min(float(str(vars_["ek_more"].get()).replace(",", ".")), 30)),
                    "ekatalog_browser_max_load_more_clicks": max(1, min(int(vars_["ek_clicks"].get()), 30)),
                    "ekatalog_browser_model_timeout_seconds": max(10, min(float(str(vars_["ek_model"].get()).replace(",", ".")), 180)),
                    "save_debug_html_on_error": bool(vars_["debug"].get()),
                    "browser_light_mode": bool(vars_["light"].get()),
                }
                self.checking_options_data = parsed
                self.mark_settings_dirty()
                win.destroy()
            except Exception as e:
                self.show_message(self.t(f"Invalid checking option: {e}", f"Некоректний параметр перевірки: {e}"), parent=win)

        buttons = ttk.Frame(frm)
        buttons.grid(row=rr, column=0, columnspan=4, sticky="ew")
        ttk.Button(buttons, text=self.t("Cancel", "Скасувати"), command=win.destroy).pack(side="right")
        ttk.Button(buttons, text=self.t("Apply", "Застосувати"), command=apply_options).pack(side="right", padx=(0, 8))
        win.update_idletasks()
        win.geometry(f"{max(ui_px(720), win.winfo_reqwidth())}x{min(max(win.winfo_reqheight(), ui_px(300)), ui_px(560))}")
        win.resizable(False, False)

    def ui_edit_seller_aliases(self):
        win=tk.Toplevel(self.root); win.title(self.t("Seller aliases","Назви продавців")); win.geometry(f"{ui_px(760)}x{ui_px(460)}"); win.transient(self.root); set_tk_window_icon(win)
        frm=ttk.Frame(win,padding=10); frm.pack(fill="both",expand=True)
        explanation=self.t("Use aliases when the same shop has different names on different sources. Example: map ‘MiyDim’ and ‘Мій Дім’ to canonical ‘МійДім’; both offers will then be treated as one seller in the combined TOP.","Aliases потрібні, коли той самий магазин має різні назви в джерелах. Приклад: зістав ‘MiyDim’ і ‘Мій Дім’ з основною назвою ‘МійДім’ — у спільному TOP це буде один продавець.")
        ttk.Label(frm,text=explanation,wraplength=720,foreground="#555").grid(row=0,column=0,columnspan=2,sticky="ew",pady=(0,8))
        table=ttk.Frame(frm); table.grid(row=1,column=0,columnspan=2,sticky="nsew"); table.columnconfigure(0,weight=1); table.rowconfigure(0,weight=1)
        tree=ttk.Treeview(table,columns=("alias","canonical"),show="headings",selectmode="browse",height=9)
        tree.heading("alias",text=self.t("Alias returned by source","Назва з джерела")); tree.heading("canonical",text=self.t("Canonical seller name","Основна назва"))
        tree.column("alias",width=300,stretch=True); tree.column("canonical",width=300,stretch=True)
        scroll=ttk.Scrollbar(table,orient="vertical",command=tree.yview); tree.configure(yscrollcommand=scroll.set)
        tree.grid(row=0,column=0,sticky="nsew"); scroll.grid(row=0,column=1,sticky="ns")
        for alias,canonical in sorted(getattr(self,"seller_aliases_data",{}).items()): tree.insert("","end",iid=alias,values=(alias,canonical))
        editor=ttk.LabelFrame(frm,text=self.t("Add or edit mapping","Додати або змінити зіставлення"),padding=8); editor.grid(row=2,column=0,columnspan=2,sticky="ew",pady=(8,0)); editor.columnconfigure(1,weight=1); editor.columnconfigure(3,weight=1)
        alias_var=tk.StringVar(); canonical_var=tk.StringVar()
        ttk.Label(editor,text=self.t("Alias","Назва з джерела")).grid(row=0,column=0,sticky="w"); alias_entry=ttk.Entry(editor,textvariable=alias_var); alias_entry.grid(row=0,column=1,sticky="ew",padx=(6,12))
        ttk.Label(editor,text=self.t("Canonical","Основна назва")).grid(row=0,column=2,sticky="w"); ttk.Entry(editor,textvariable=canonical_var).grid(row=0,column=3,sticky="ew",padx=(6,0))
        def load_selected(_event=None):
            selected=tree.selection()
            if not selected:return
            values=tree.item(selected[0],"values"); alias_var.set(str(values[0])); canonical_var.set(str(values[1])); alias_entry.focus_set()
        def add_or_update():
            alias=str(alias_var.get()).strip(); canonical=str(canonical_var.get()).strip(); key=seller_match_key(alias)
            if not key or not canonical:
                self.show_message(self.t("Enter both an alias and a canonical seller name.","Вкажи назву з джерела та основну назву продавця."),parent=win); return
            if tree.exists(key): tree.item(key,values=(alias,canonical)); tree.selection_set(key)
            else: tree.insert("","end",iid=key,values=(alias,canonical)); tree.selection_set(key)
            alias_var.set(""); canonical_var.set(""); alias_entry.focus_set()
        def remove_selected():
            for iid in tree.selection(): tree.delete(iid)
            alias_var.set(""); canonical_var.set("")
        def insert_example():
            for alias,canonical in (("MiyDim","МійДім"),("Мій Дім","МійДім")):
                key=seller_match_key(alias)
                if tree.exists(key): tree.item(key,values=(alias,canonical))
                else: tree.insert("","end",iid=key,values=(alias,canonical))
        def clear_all():
            if not self.ask_yes_no(self.t("Remove all seller aliases?","Видалити всі aliases продавців?"),parent=win):return
            tree.delete(*tree.get_children())
        actions=ttk.Frame(frm); actions.grid(row=3,column=0,columnspan=2,sticky="ew",pady=(8,0))
        ttk.Button(actions,text=self.t("Add / update","Додати / оновити"),command=add_or_update).pack(side="left"); ttk.Button(actions,text=self.t("Remove selected","Видалити вибране"),command=remove_selected).pack(side="left",padx=(6,0)); ttk.Button(actions,text=self.t("Insert example","Додати приклад"),command=insert_example).pack(side="left",padx=(6,0)); ttk.Button(actions,text=self.t("Clear all","Очистити все"),command=clear_all).pack(side="left",padx=(6,0))
        def save():
            aliases={}
            for iid in tree.get_children():
                alias,canonical=[str(x).strip() for x in tree.item(iid,"values")[:2]]
                key=seller_match_key(alias)
                if not key: continue
                if not canonical: continue
                aliases[key]=canonical
            self.seller_aliases_data=aliases; self.mark_settings_dirty(); win.destroy()
        ttk.Button(actions,text=self.t("Cancel","Скасувати"),command=win.destroy).pack(side="right"); ttk.Button(actions,text=self.t("Apply","Застосувати"),command=save).pack(side="right",padx=(0,8))
        tree.bind("<Double-1>",load_selected); tree.bind("<<TreeviewSelect>>",load_selected)
        frm.columnconfigure(0,weight=1); frm.rowconfigure(1,weight=1)
        alias_entry.focus_set()

    def run_in_background(self, work, done) -> None:
        """Run network work off the UI thread, then call done(result, error) on the UI thread."""
        def job():
            result=None; error=None
            try: result=work()
            except Exception as e: error=e
            self.ui_queue.put(("ui_call",lambda:done(result,error)))
        threading.Thread(target=job,name="ui-background",daemon=True).start()

    def resend_notification(self, row: dict, parent=None, after=None) -> None:
        """Send a message from the history again and say honestly whether it went out."""
        metadata={"product":row.get("product",""),"source":row.get("source",""),"event":"manual_resend"}
        def done(result,error):
            text={
                "sent":self.t("Message sent again.","Повідомлення надіслано ще раз."),
                "off":self.t("Telegram is turned off in Settings, so nothing was sent.","Telegram вимкнено в налаштуваннях, тому нічого не надіслано."),
                "skipped":self.t("Add the bot token and chat ID in Settings first.","Спочатку вкажи токен бота й chat ID у налаштуваннях."),
            }.get(result) or self.t(f"The message was not sent. {error or 'See the Log for the reason.'}",f"Повідомлення не надіслано. {error or 'Причина є в журналі.'}")
            try: window=parent if parent is not None and parent.winfo_exists() else self.root
            except Exception: window=self.root
            self.show_message(text,parent=window)
            if after is not None: after()
        self.run_in_background(lambda:self.notify_telegram(str(row.get("message") or ""),metadata=metadata,bypass_quiet=True),done)

    def ui_notification_history(self):
        win=tk.Toplevel(self.root); win.title(self.t("Notification history","Історія сповіщень")); win.geometry(f"{ui_px(1000)}x{ui_px(560)}"); win.transient(self.root); set_tk_window_icon(win)
        frm=ttk.Frame(win,padding=10); frm.pack(fill="both",expand=True)
        table=ttk.Frame(frm); table.pack(fill="both",expand=True); table.columnconfigure(0,weight=1); table.rowconfigure(0,weight=1)
        tree=ttk.Treeview(table,columns=("time","product","event","channel","status"),show="headings",height=18,selectmode="browse")
        for c,txt,w in (("time",self.t("Time","Час"),180),("product",self.t("Product","Товар"),230),("event",self.t("Event","Подія"),150),("channel",self.t("Channel","Канал"),90),("status",self.t("Status","Статус"),230)):
            tree.heading(c,text=txt); tree.column(c,width=w,stretch=c in {"product","status"})
        yscroll=ttk.Scrollbar(table,orient="vertical",command=tree.yview); xscroll=ttk.Scrollbar(table,orient="horizontal",command=tree.xview)
        tree.configure(yscrollcommand=yscroll.set,xscrollcommand=xscroll.set)
        tree.grid(row=0,column=0,sticky="nsew"); yscroll.grid(row=0,column=1,sticky="ns"); xscroll.grid(row=1,column=0,sticky="ew")
        by_iid={}
        def refresh_rows():
            tree.delete(*tree.get_children()); by_iid.clear()
            rows=read_jsonl(NOTIFICATION_HISTORY_FILE,1000)
            for i,row in enumerate(reversed(rows)):
                iid=f"n{i}"; by_iid[iid]=row; tree.insert("","end",iid=iid,values=(row.get("timestamp",""),row.get("product",""),row.get("event",""),row.get("channel",""),row.get("status","")))
        refresh_rows()
        def resend():
            sel=tree.selection()
            if not sel:return
            row=by_iid.get(sel[0],{}); msg=str(row.get("message") or "")
            if not msg:return
            self.resend_notification(row,win)
        def copy_msg():
            sel=tree.selection()
            if not sel:return
            msg=str(by_iid.get(sel[0],{}).get("message") or ""); win.clipboard_clear(); win.clipboard_append(msg)
        def clear_history():
            if not self.ask_yes_no(self.t("Clear the complete notification history? This cannot be undone.","Очистити всю історію сповіщень? Цю дію неможливо скасувати."),parent=win):return
            try:
                NOTIFICATION_HISTORY_FILE.write_text("",encoding="utf-8"); refresh_rows()
            except Exception as e:
                self.show_message(self.t(f"Could not clear notification history: {e}",f"Не вдалося очистити історію сповіщень: {e}"),parent=win)
        b=ttk.Frame(frm); b.pack(fill="x",pady=(8,0)); ttk.Button(b,text=self.t("Resend","Надіслати знову"),command=resend).pack(side="left"); ttk.Button(b,text=self.t("Copy message","Копіювати повідомлення"),command=copy_msg).pack(side="left",padx=(6,0)); ttk.Button(b,text=self.t("Open file","Відкрити файл"),command=lambda:(os.startfile(NOTIFICATION_HISTORY_FILE) if os.name=="nt" else webbrowser.open(NOTIFICATION_HISTORY_FILE.as_uri())) if NOTIFICATION_HISTORY_FILE.exists() else None).pack(side="left",padx=(6,0)); ttk.Button(b,text=self.t("Clear history","Очистити історію"),command=clear_history).pack(side="left",padx=(12,0)); ttk.Button(b,text=self.t("Close","Закрити"),command=win.destroy).pack(side="right")

    def ui_open_history(self):
        product=self._selected_product()
        if not product:
            self.show_message(self.t("Select a product.","Вибери товар."),parent=self.root)
            return
        tids={str(t.get("id")) for t in self._product_targets(str(product.get("id")))}
        points=read_best_history([HISTORY_FILE,APP_DIR/"history_v3.csv"],tids,40000)
        win=tk.Toplevel(self.root); win.title(f"{self.t('Price history','Історія цін')} — {product.get('name')}"); win.geometry(f"{ui_px(980)}x{ui_px(650)}"); win.transient(self.root); set_tk_window_icon(win)
        frm=ttk.Frame(win,padding=10); frm.pack(fill="both",expand=True)
        controls=ttk.Frame(frm); controls.pack(fill="x")
        everything=self.t("All","Усі")
        source_var=tk.StringVar(value=everything); days_var=tk.StringVar(value="30")
        sources=[everything]+sorted({source_label(str(p.get("source",""))) for p in points})
        ttk.Label(controls,text=self.t("Source","Джерело")).pack(side="left"); ttk.Combobox(controls,textvariable=source_var,values=sources,state="readonly",width=14).pack(side="left",padx=(6,14)); ttk.Label(controls,text=self.t("Days","Днів")).pack(side="left"); ttk.Combobox(controls,textvariable=days_var,values=["7","30","90",everything],state="readonly",width=8).pack(side="left",padx=(6,14))
        stats_var=tk.StringVar(value=""); ttk.Label(controls,textvariable=stats_var,font=("Segoe UI",9,"bold")).pack(side="left",padx=(10,0))
        canvas=tk.Canvas(frm,bg="white",highlightthickness=1,highlightbackground="#bbb"); canvas.pack(fill="both",expand=True,pady=(10,8))
        def filtered():
            out=[]; now=datetime.now().astimezone(); days=days_var.get()
            for row in points:
                if source_var.get()!=everything and source_label(str(row.get("source","")))!=source_var.get():continue
                try: dt=datetime.strptime(str(row.get("timestamp")),"%Y-%m-%d %H:%M:%S %z")
                except Exception:continue
                if days!=everything and (now-dt).total_seconds()>int(days)*86400:continue
                out.append((dt,int(row["price"]),str(row.get("source","")),str(row.get("shop",""))))
            return sorted(out,key=lambda x:x[0])
        def draw(*_):
            canvas.delete("all"); pts=filtered(); w=max(canvas.winfo_width(),400); h=max(canvas.winfo_height(),300)
            if not pts:
                canvas.create_text(w/2,h/2,text=self.t("No price history yet. Run a few checks first.","Історії цін ще немає. Спершу виконай кілька перевірок."),fill="#555"); stats_var.set(self.t("No data","Немає даних")); return
            prices=[x[1] for x in pts]; lo=min(prices); hi=max(prices); avg=sum(prices)/len(prices); stats_var.set(self.t(f"Current {fmt_price(prices[-1])} · Min {fmt_price(lo)} · Max {fmt_price(hi)} · Avg {fmt_price(round(avg))} · {len(pts)} points",f"Зараз {fmt_price(prices[-1])} · мін. {fmt_price(lo)} · макс. {fmt_price(hi)} · сер. {fmt_price(round(avg))} · точок: {len(pts)}"))

            # The old fixed 55 px left margin clipped the first digit(s) from labels
            # such as "58 000 грн" on Windows/DPI-scaled displays. Measure the actual
            # rendered label width and reserve enough room for the widest Y-axis value.
            try:
                axis_font=tkfont.nametofont("TkDefaultFont") if tkfont else None
                label_width=max(axis_font.measure(fmt_price(lo)),axis_font.measure(fmt_price(hi))) if axis_font else 76
            except Exception:
                label_width=76
            left_pad=max(82,label_width+18); right_pad=34; top_pad=58; bottom_pad=58
            plot_w=max(w-left_pad-right_pad,1); plot_h=max(h-top_pad-bottom_pad,1)

            t0=pts[0][0].timestamp(); t1=pts[-1][0].timestamp(); span=max(t1-t0,1)
            # Give the series a small vertical breathing room so min/max lines do not
            # sit directly on the frame while keeping tick labels based on real prices.
            raw_span=max(hi-lo,1); y_margin=max(raw_span*0.04,1)
            plot_lo=lo-y_margin; plot_hi=hi+y_margin; pspan=max(plot_hi-plot_lo,1)

            x0=left_pad; x1=w-right_pad; y0=top_pad; y1=h-bottom_pad
            canvas.create_line(x0,y1,x1,y1,fill="#777"); canvas.create_line(x0,y0,x0,y1,fill="#777")

            # Full-width Y labels + light grid lines at max/mid/min.
            mid=(lo+hi)/2
            for value in (hi,mid,lo):
                y=y1-(value-plot_lo)/pspan*plot_h
                canvas.create_line(x0,y,x1,y,fill="#e8e8e8")
                canvas.create_text(x0-8,y,text=fmt_price(round(value)),anchor="e",fill="#555")

            source_groups={}
            for dt,price,src,shop in pts: source_groups.setdefault(src,[]).append((dt,price,shop))
            colours=[pm_ui.SOURCE_COLORS.get(src,pm_ui.OTHER_SOURCE) for src in sorted(source_groups)]
            for idx,(src,rows) in enumerate(sorted(source_groups.items())):
                coords=[]
                for dt,price,_shop in rows:
                    x=x0+(dt.timestamp()-t0)/span*plot_w; y=y1-(price-plot_lo)/pspan*plot_h; coords.extend((x,y))
                if len(coords)>=4: canvas.create_line(*coords,fill=colours[idx],width=2,smooth=False)
                elif coords: canvas.create_oval(coords[0]-2,coords[1]-2,coords[0]+2,coords[1]+2,fill=colours[idx],outline="")
                canvas.create_text(x0+10+idx*120,14,text=source_label(src),anchor="w",fill=colours[idx])
            canvas.create_text(x0,y1+20,text=pts[0][0].strftime("%Y-%m-%d"),anchor="w",fill="#555"); canvas.create_text(x1,y1+20,text=pts[-1][0].strftime("%Y-%m-%d"),anchor="e",fill="#555")
        source_var.trace_add("write",draw); days_var.trace_add("write",draw); canvas.bind("<Configure>",draw)
        b=ttk.Frame(frm); b.pack(fill="x"); ttk.Button(b,text=self.t("Open history CSV","Відкрити CSV історії"),command=lambda:os.startfile(HISTORY_FILE) if os.name=="nt" and HISTORY_FILE.exists() else None).pack(side="left"); ttk.Button(b,text=self.t("Close","Закрити"),command=win.destroy).pack(side="right")
        win.after(150,draw)

    # ---------------------------------------------------------------- updates
    def _update_state(self) -> dict:
        data = _read_json(UPDATE_STATE_FILE)
        return data if isinstance(data, dict) else {}

    def _save_update_state(self, data: dict) -> None:
        write_text_atomic(UPDATE_STATE_FILE, json.dumps(data, ensure_ascii=False, indent=2))

    def update_worker(self):
        """Background schedule: check GitHub daily/weekly as set in Settings."""
        if pm_update is None:
            return
        if self.stop_event.wait(90):
            return
        while not self.stop_event.is_set():
            try:
                freq = str(self.current_settings().get("update_check_frequency", "daily"))
                interval = pm_update.FREQUENCIES.get(freq)
                if interval and time.time() - float(self._update_state().get("last_check_ts") or 0) >= interval:
                    self.check_for_updates(manual=False)
            except Exception as e:
                log(f"Scheduled update check failed: {e}")
            if self.stop_event.wait(600):
                return

    def check_for_updates(self, manual: bool = True) -> tuple[Optional[dict], bool]:
        """Ask GitHub for the latest release. Returns (release info, newer available)."""
        if pm_update is None:
            raise RuntimeError("Updater is not available in this build")
        state = self._update_state()
        try:
            info = pm_update.fetch_latest_release(APP_VERSION)
        except Exception as e:
            freq = str(self.current_settings().get("update_check_frequency", "daily"))
            interval = pm_update.FREQUENCIES.get(freq, 86400)
            # Retry a failed scheduled check after ~6 hours instead of waiting a full period.
            state.update({"last_error": str(e), "last_attempt": now_str(), "last_check_ts": time.time() - interval + 6 * 3600})
            self._save_update_state(state)
            log(f"Update check failed: {e}")
            self.ui_queue.put(("update_state",))
            if manual:
                raise
            return None, False
        available = is_newer_version(info["version"], APP_VERSION)
        state.update({"last_check_ts": time.time(), "last_check": now_str(), "last_error": "", "latest_version": info["version"],
                      "latest": info if available else {}})
        self._save_update_state(state)
        log(f"Update check: installed {APP_VERSION}, latest {info['version']}{' — update available' if available else ''}")
        self.ui_queue.put(("update_state",))
        if available and not manual and state.get("skipped_version") != info["version"]:
            if bool(self.current_settings().get("update_auto_install", False)) and IS_FROZEN:
                self._auto_install_update(info)
        return info, available

    def _auto_install_update(self, info: dict) -> None:
        log(f"Auto-update to {info['version']}: downloading")
        path = pm_update.download_update(info, UPDATE_DOWNLOAD_DIR, APP_VERSION)
        # Never swap the program in the middle of a price check.
        deadline = time.time() + 1800
        while self.check_lock.locked() and time.time() < deadline and not self.stop_event.is_set():
            self.stop_event.wait(15)
        if self.stop_event.is_set() or self.check_lock.locked():
            log("Auto-update postponed: a price check is still running")
            return
        self.install_downloaded_update(path, info)

    def install_downloaded_update(self, path: Path, info: dict) -> None:
        """Back up data, swap the EXE in place and restart. Frozen (EXE) builds only."""
        if not IS_FROZEN:
            raise RuntimeError("Automatic install works only in the portable EXE")
        try:
            stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
            create_data_backup(BACKUPS_DIR / f"PriceMonitor_before_update_{info.get('version', 'new')}_{stamp}.zip")
        except Exception as e:
            log(f"Pre-update backup failed (continuing): {e}")
        old = pm_update.apply_update(path, Path(sys.executable), os.getpid())
        log(f"Updated {APP_VERSION} -> {info.get('version')}; previous EXE kept as {old.name} until next start. Restarting.")
        self.ui_queue.put(("exit",))
        self.on_exit()

    def ui_updates(self):
        if getattr(self, "ui", None) is not None:
            self.ui.open_update_dialog()

    def build_gui(self):
        if tk is None or ttk is None or pm_ui is None:
            raise RuntimeError("Tkinter unavailable")
        enable_dpi_awareness()
        configure_windows_app_identity()
        self.root = tk.Tk()
        try:
            pm_ui.install_dpi_scaling(self.root, system_dpi())
        except Exception as e:
            log(f"DPI scaling unavailable: {e}")
        self.root.title(f"{DISPLAY_NAME} v{APP_VERSION}")
        set_tk_window_icon(self.root)
        # v3.1: freely resizable sidebar layout.  F11 toggles fullscreen, Esc leaves it.
        width, height = ui_px(1360), ui_px(860)
        try:
            width = min(width, self.root.winfo_screenwidth() - 60)
            height = min(height, self.root.winfo_screenheight() - 80)
            sx = max(0, (self.root.winfo_screenwidth() - width) // 2)
            sy = max(0, (self.root.winfo_screenheight() - height) // 2 - 20)
        except Exception:
            sx = sy = 0
        self._normal_fixed_size = (width, height)
        self._normal_size_guard_pending = False
        self._main_fullscreen = False
        self.root.geometry(f"{width}x{height}+{sx}+{sy}")
        self.root.minsize(ui_px(1060), ui_px(660))
        self.root.resizable(True, True)
        self.root.bind("<F11>", self.toggle_main_fullscreen, add="+")
        self.root.bind("<Escape>", self.exit_main_fullscreen, add="+")
        self.root.protocol("WM_DELETE_WINDOW", self.hide_window)

        state = load_state()
        self.status_var = tk.StringVar(value=self.status)
        self.next_var = tk.StringVar(value="—")
        self.last_var = tk.StringVar(value=state.get("last_success", "—"))
        self.last_error_var = tk.StringVar(value=compact_error_string(state.get("last_error", ""), 260) if state.get("last_error") else "—")
        self.last_error_time_var = tk.StringVar(value=state.get("last_error_time", "—") or "—")
        self.save_status_var = tk.StringVar(value=self.t("Saved ✓", "Збережено ✓"))

        self.ui = pm_ui.MainWindow(self, sys.modules[__name__])
        self.ui.build()

        self.root.after(250, self.process_ui_queue)
        self.root.after(500, self.refresh_log_view)
        self.root.after(1000, self.update_countdown)
        if self.show_on_start:
            self.root.deiconify()
        else:
            self.root.withdraw()

    def _apply_autostart(self, st: dict) -> str:
        """Apply "start with Windows". Returns a warning when Windows refused (company policy, antivirus)."""
        try:
            set_autostart(bool(st.get("autostart", True)))
            return ""
        except OSError as e:
            log(f"Could not change autostart: {e}")
            return tr(st, f"Windows did not let the app change autostart: {e}", f"Windows не дозволила змінити автозапуск: {e}")

    def _default_backup_path(self, prefix: str = "PriceMonitor_backup") -> Path:
        stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
        return BACKUPS_DIR / f"{prefix}_{stamp}.zip"

    def ui_backup_all_data(self):
        if not self.check_lock.acquire(blocking=False):
            self.show_message(self.t("Wait for the current check to finish, then retry Backup.", "Зачекай завершення поточної перевірки та повтори резервне копіювання."), parent=self.root)
            return
        try:
            # A full backup should normally contain what the user currently sees in Settings.
            # If there are unsaved edits, explicitly ask whether to save them first.
            if self.save_status_var is not None and self.save_status_var.get() in {"Unsaved changes", "Незбережені зміни"}:
                answer = self.ask_yes_no_cancel(
                    self.t(
                        "There are unsaved settings. Save them before backup?\n\nYes — Save + Backup\nNo — Back up the last saved state\nCancel — cancel",
                        "Є незбережені налаштування. Зберегти їх перед резервним копіюванням?\n\nТак — зберегти й створити копію\nНі — копіювати останній збережений стан\nСкасувати — нічого не робити",
                    ),
                    parent=self.root,
                )
                if answer is None:
                    return
                if answer:
                    st = self.ui_collect_settings()
                    save_settings(st)
                    with self.settings_lock:
                        self.settings = st
                    self._apply_autostart(st)
                    self.request_reschedule()
                    self.refresh_targets_tree()
                    self.save_status_var.set(self.t("Saved ✓", "Збережено ✓"))
                    log(f"Settings saved automatically before full backup: targets={len(st.get('targets', []))}")

            default_path = self._default_backup_path()
            path = filedialog.asksaveasfilename(
                parent=self.root,
                title=self.t("Backup all Price Monitor data", "Резервна копія всіх даних Price Monitor"),
                initialdir=str(BACKUPS_DIR),
                initialfile=default_path.name,
                defaultextension=".zip",
                filetypes=[(self.t("ZIP backup", "Резервна ZIP-копія"), "*.zip")],
            ) if filedialog else str(default_path)
            if not path:
                return
            created = create_data_backup(Path(path))
            log(f"Full data backup created: {created}")
            if self.telegram_status_var is not None:
                self.telegram_status_var.set(self.t(f"Backup created: {created.name} ✅", f"Резервну копію створено: {created.name} ✅"))
            self.show_message(self.t(f"Backup created successfully:\n{created}", f"Резервну копію успішно створено:\n{created}"), parent=self.root)
        except Exception as e:
            log(f"Backup failed: {e}\n{traceback.format_exc()}")
            self.show_message(self.t(f"Backup failed:\n{e}", f"Не вдалося створити резервну копію:\n{e}"), parent=self.root)
        finally:
            self.check_lock.release()

    def _apply_restored_settings_to_ui(self, st: dict) -> None:
        # Everything read from the previous data folder is stale now.
        self._quiet_items = None
        _HISTORY_BACKLOG.clear()
        if getattr(self, "ui", None) is not None:
            self.ui.forget_cached_data()
        self.targets_data = [dict(t) for t in st.get("targets", [])]
        self.products_data = [dict(p) for p in st.get("products", [])]
        self.seller_aliases_data = parse_seller_aliases(st.get("seller_aliases", {}))
        self.update_manifest_url_data = str(st.get("update_manifest_url", "") or "")
        self.telegram_templates_data = normalize_telegram_templates(st.get("telegram_templates"))
        self.telegram_test_bot_token_data = str(st.get("telegram_template_test_bot_token", ""))
        self.telegram_test_chat_id_data = str(st.get("telegram_template_test_chat_id", ""))
        self.checking_options_data = {key: st.get(key, DEFAULT_SETTINGS[key]) for key in ("browser_channel", "browser_headless", "browser_navigation_timeout_seconds", "source_retry_count", "source_retry_delay_seconds", "challenge_wait_seconds", "ekatalog_browser_wait_seconds", "ekatalog_browser_load_more_wait_seconds", "ekatalog_browser_max_load_more_clicks", "ekatalog_browser_model_timeout_seconds", "save_debug_html_on_error", "browser_light_mode")}
        values = {
            "language": "Українська" if language_code(st) == "uk" else "English",
            "interval_minutes": str(st.get("interval_minutes", 15)),
            "top_n": str(st.get("top_n", 5)),
            "notify_min_change_abs": str(st.get("notify_min_change_abs", 100)),
            "notify_min_change_percent": str(st.get("notify_min_change_percent", 0.3)),
            "autostart": bool(st.get("autostart", True)),
            "start_in_tray": bool(st.get("start_in_tray", True)),
            "run_update_on_startup": bool(st.get("run_update_on_startup", True)),
            "local_notifications_enabled": bool(st.get("local_notifications_enabled", True)),
            "notify_on_price_change": bool(st.get("notify_on_price_change", True)),
            "notify_on_top_change": bool(st.get("notify_on_top_change", True)),
            "telegram_enabled": bool(st.get("telegram_enabled", False)),
            "telegram_bot_token": str(st.get("telegram_bot_token", "")),
            "telegram_chat_id": str(st.get("telegram_chat_id", "")),
            "telegram_notify_errors": bool(st.get("telegram_notify_errors", True)),
            "telegram_notify_every_check": bool(st.get("telegram_notify_every_check", False)),
            "telegram_skip_unchanged": bool(st.get("telegram_skip_unchanged", True)),
            "telegram_notify_initial": bool(st.get("telegram_notify_initial", True)),
            "telegram_digest_mode": bool(st.get("telegram_digest_mode", False)),
            "telegram_compact_mode": bool(st.get("telegram_compact_mode", True)),
            "quiet_hours_enabled": bool(st.get("quiet_hours_enabled", False)),
            "quiet_hours_start": str(st.get("quiet_hours_start", "23:00")),
            "quiet_hours_end": str(st.get("quiet_hours_end", "08:00")),
            "quiet_hours_critical_bypass": bool(st.get("quiet_hours_critical_bypass", True)),
            "update_check_frequency": str(st.get("update_check_frequency", "daily")),
            "update_auto_install": bool(st.get("update_auto_install", False)),
        }
        for name, value in values.items():
            var = self.vars.get(name)
            if var is not None:
                try:
                    var.set(value)  # type: ignore[attr-defined]
                except Exception:
                    pass
        self.refresh_targets_tree()
        state = load_state()
        if self.last_var is not None:
            self.last_var.set(state.get("last_success", "—"))
        if self.last_error_var is not None:
            err = state.get("last_error", "")
            self.last_error_var.set(compact_error_string(err, 260) if err else "—")
        if self.last_error_time_var is not None:
            self.last_error_time_var.set(state.get("last_error_time", "—") or "—")
        if self.save_status_var is not None:
            self.save_status_var.set(tr(st, "Restored ✓", "Відновлено ✓"))
        self._last_log_snapshot = "__force__"
        self.refresh_log_view(False)

    def ui_restore_all_data(self):
        if not self.check_lock.acquire(blocking=False):
            self.show_message(self.t("Wait for the current check to finish, then retry Restore.", "Зачекай завершення поточної перевірки та повтори відновлення."), parent=self.root)
            return
        try:
            path = filedialog.askopenfilename(
                parent=self.root,
                title=self.t("Restore Price Monitor full-data backup", "Відновити повну резервну копію Price Monitor"),
                initialdir=str(BACKUPS_DIR),
                filetypes=[(self.t("ZIP backup", "Резервна ZIP-копія"), "*.zip"), (self.t("All files", "Усі файли"), "*.*")],
            ) if filedialog else ""
            if not path:
                return
            if not self.ask_yes_no(
                self.t(
                    "Restore will replace the current settings, products, history, state, browser state and log with data from the backup.\n\n"
                    "The app will first create a safety backup of the current state.\n\nContinue?",
                    "Відновлення замінить поточні налаштування, товари, історію, стан, стан браузера та журнал даними з резервної копії.\n\n"
                    "Перед цим програма автоматично створить страхову копію поточного стану.\n\nПродовжити?",
                ),
                parent=self.root,
            ):
                return

            safety = self._default_backup_path("PriceMonitor_before_restore")
            create_data_backup(safety)
            restored_count = restore_data_backup(Path(path))
            st = load_settings()
            with self.settings_lock:
                self.settings = st
            self._apply_restored_settings_to_ui(st)
            self._apply_autostart(st)
            self.request_reschedule()
            log(f"Full data restore completed from {path}; files={restored_count}; safety_backup={safety}")
            if self.telegram_status_var is not None:
                self.telegram_status_var.set(self.t("Full data restored ✅", "Усі дані відновлено ✅"))
            self.show_message(
                self.t(
                    f"Restore complete.\n\nRestored files: {restored_count}\nSafety backup: {safety}",
                    f"Відновлення завершено.\n\nВідновлено файлів: {restored_count}\nСтрахова копія: {safety}",
                ),
                parent=self.root,
            )
        except Exception as e:
            log(f"Restore failed: {e}\n{traceback.format_exc()}")
            self.show_message(self.t(f"Restore failed:\n{e}", f"Помилка відновлення:\n{e}"), parent=self.root)
        finally:
            self.check_lock.release()

    def _read_log_tail(self, max_lines: int = 220) -> str:
        try:
            if not LOG_FILE.exists(): return self.t("Log is empty.","Журнал порожній.")
            with LOG_FILE.open("rb") as f:
                f.seek(0, os.SEEK_END); size=f.tell(); f.seek(max(0, size-96_000))
                text=f.read().decode("utf-8", errors="replace")
            lines=text.splitlines()
            if size>96_000 and lines: lines=lines[1:]  # first line may be cut in half
            return "\n".join(lines[-max_lines:])
        except Exception as e: return self.t(f"Could not read log: {e}",f"Не вдалося прочитати журнал: {e}")

    def _window_visible(self) -> bool:
        try: return bool(self.root) and str(self.root.state())!="withdrawn" and bool(self.root.winfo_viewable())
        except Exception: return False

    def refresh_log_view(self, reschedule: bool = True):
        if not self.root: return
        if self.log_text is None:
            # The log page is built when first opened; keep the refresh loop alive until then.
            if reschedule: self.root.after(1500,self.refresh_log_view)
            return
        ui=getattr(self,"ui",None)
        on_screen=self._window_visible() and (ui is None or ui.log_visible())
        if on_screen or not reschedule:
            try: st=LOG_FILE.stat(); sig=(st.st_size, st.st_mtime_ns)
            except Exception: sig=None
            if sig!=getattr(self,"_log_sig",None) or self._last_log_snapshot=="__force__":
                self._log_sig=sig
                snapshot=self._read_log_tail()
                if snapshot!=self._last_log_snapshot:
                    self._last_log_snapshot=snapshot; self.log_text.configure(state="normal"); self.log_text.delete("1.0","end"); self.log_text.insert("1.0",snapshot); self.log_text.see("end"); self.log_text.configure(state="disabled")
        if reschedule:
            try: self.root.after(1500 if on_screen else 4000,self.refresh_log_view)
            except Exception: pass

    def copy_log_text(self, event=None):
        if not self.root or self.log_text is None:
            return "break" if event is not None else None
        try:
            try:
                text = self.log_text.get("sel.first", "sel.last")
            except Exception:
                text = self.log_text.get("1.0", "end-1c")
            if not text:
                return "break" if event is not None else None
            self.root.clipboard_clear(); self.root.clipboard_append(text)
            if self.telegram_status_var is not None:
                self.telegram_status_var.set(self.t("Log text copied ✅", "Текст журналу скопійовано ✅"))
        except Exception as e:
            if self.telegram_status_var is not None: self.telegram_status_var.set(self.t(f"Copy log error: {e}", f"Не вдалося скопіювати журнал: {e}"))
        return "break" if event is not None else None

    def show_log_context_menu(self, event):
        if tk is None or self.log_text is None:
            return
        menu = tk.Menu(self.log_text, tearoff=0)
        menu.add_command(label=self.t("Copy", "Копіювати"), command=self.copy_log_text)
        menu.add_command(label=self.t("Select all", "Вибрати все"), command=lambda: (self.log_text.tag_add("sel", "1.0", "end-1c"), self.log_text.mark_set("insert", "1.0"), self.log_text.see("insert")))
        try:
            menu.tk_popup(event.x_root, event.y_root)
        finally:
            try: menu.grab_release()
            except Exception: pass

    def open_log_file(self):
        try:
            if not LOG_FILE.exists(): LOG_FILE.touch()
            if os.name=="nt": os.startfile(LOG_FILE)  # type: ignore[attr-defined]
            else: subprocess.Popen(["xdg-open",str(LOG_FILE)])
        except Exception as e:
            self.show_message(self.t(f"Could not open log: {e}", f"Не вдалося відкрити журнал: {e}"), parent=self.root)

    def clear_log(self):
        try: LOG_FILE.write_text("",encoding="utf-8"); self._last_log_snapshot="__force__"; self.refresh_log_view(False)
        except Exception as e:
            self.show_message(self.t(f"Could not clear log: {e}", f"Не вдалося очистити журнал: {e}"), parent=self.root)

    def copy_diagnostics(self):
        state=load_state(); payload="\n".join([f"{DISPLAY_NAME} v{APP_VERSION}",f"Status: {self.status}",f"Last success: {state.get('last_success','—')}",f"Last error: {state.get('last_error','—')}",f"Last error time: {state.get('last_error_time','—')}",f"Data dir: {APP_DIR}","", "--- TARGETS ---", *[f"on={t.get('enabled')} notify={t.get('notify', True)} | {t.get('name')} | {t.get('source')} | {t.get('url')}" for t in self.targets_data], "", "--- LOG TAIL ---",self._read_log_tail(140)])
        self.root.clipboard_clear(); self.root.clipboard_append(payload)
        if self.telegram_status_var is not None: self.telegram_status_var.set(self.t("Diagnostics copied ✅","Діагностику скопійовано ✅"))

    def _var_get(self,name:str): return self.vars[name].get()  # type: ignore[attr-defined]

    def mark_settings_dirty(self, *_args):
        if self.save_status_var is not None:
            try: self.save_status_var.set(self.t("Unsaved changes", "Незбережені зміни"))
            except Exception: pass

    def ui_collect_settings(self) -> dict:
        st=self.current_settings()
        language="uk" if str(self._var_get("language")).strip().lower().startswith(("укр", "ukr")) else "en"
        ui_text=lambda en, uk: tr({"language": language}, en, uk)
        interval=float(str(self._var_get("interval_minutes")).replace(",","."))
        if not math.isfinite(interval) or interval<0.5: raise ValueError(ui_text("Interval must be at least 0.5 minutes","Інтервал має бути не менше 0,5 хв"))
        top_n=int(self._var_get("top_n"))
        if not 1<=top_n<=20: raise ValueError(ui_text("TOP positions must be from 1 to 20","Кількість позицій TOP має бути від 1 до 20"))
        min_change_abs=parse_price(self._var_get("notify_min_change_abs"))
        if bool(self._var_get("quiet_hours_enabled")):
            for name in ("quiet_hours_start","quiet_hours_end"):
                if not re.fullmatch(r"([01]?\d|2[0-3]):[0-5]\d",str(self._var_get(name)).strip()): raise ValueError(ui_text("Quiet hours need a 24-hour time, for example 23:00","Для тихих годин потрібен час у форматі 24 год, наприклад 23:00"))
            if parse_hhmm(self._var_get("quiet_hours_start"),dtime(23,0))==parse_hhmm(self._var_get("quiet_hours_end"),dtime(8,0)): raise ValueError(ui_text("Quiet hours must start and end at different times","Тихі години мають починатися й закінчуватися в різний час"))
        min_change_percent=max(0.0,float(str(self._var_get("notify_min_change_percent")).replace(",",".")))
        targets=normalize_targets(self.targets_data)
        targets, products = ensure_product_model(targets, self.products_data)
        if not targets or not products: raise ValueError(ui_text("Add at least one product with a Hotline or E-Katalog source","Додай хоча б один товар із джерелом Hotline або E-Katalog"))
        if not any(p.get("enabled",True) and any(t.get("enabled",True) for t in targets_for_product(targets,str(p.get("id")))) for p in products): raise ValueError(ui_text("Enable at least one product and one of its sources","Увімкни хоча б один товар і одне з його джерел"))
        self.targets_data=[dict(t) for t in targets]; self.products_data=[dict(p) for p in products]
        st.update({"targets":targets,"products":products,"language":language,"interval_minutes":interval,"top_n":top_n,"notify_min_change_abs":min_change_abs,"notify_min_change_percent":min_change_percent,"autostart":bool(self._var_get("autostart")),"run_update_on_startup":bool(self._var_get("run_update_on_startup")),"local_notifications_enabled":bool(self._var_get("local_notifications_enabled")),"notify_on_price_change":bool(self._var_get("notify_on_price_change")),"notify_on_top_change":bool(self._var_get("notify_on_top_change")),"telegram_enabled":bool(self._var_get("telegram_enabled")),"telegram_bot_token":str(self._var_get("telegram_bot_token")).strip(),"telegram_chat_id":str(self._var_get("telegram_chat_id")).strip(),"telegram_notify_errors":bool(self._var_get("telegram_notify_errors")),"telegram_notify_every_check":bool(self._var_get("telegram_notify_every_check")),"telegram_skip_unchanged":bool(self._var_get("telegram_skip_unchanged")),"telegram_notify_initial":bool(self._var_get("telegram_notify_initial")),"telegram_digest_mode":bool(self._var_get("telegram_digest_mode")),"telegram_compact_mode":bool(self._var_get("telegram_compact_mode")),"quiet_hours_enabled":bool(self._var_get("quiet_hours_enabled")),"quiet_hours_start":str(self._var_get("quiet_hours_start")).strip() or "23:00","quiet_hours_end":str(self._var_get("quiet_hours_end")).strip() or "08:00","quiet_hours_critical_bypass":bool(self._var_get("quiet_hours_critical_bypass")),"seller_aliases":dict(getattr(self,"seller_aliases_data",parse_seller_aliases(st.get("seller_aliases",{})))),"update_manifest_url":str(getattr(self,"update_manifest_url_data",st.get("update_manifest_url","") or "")).strip(),"telegram_template_test_bot_token":str(self.telegram_test_bot_token_data).strip(),"telegram_template_test_chat_id":str(self.telegram_test_chat_id_data).strip(),"telegram_templates":normalize_telegram_templates(self.telegram_templates_data)})
        st.update(dict(getattr(self,"checking_options_data",{})))
        freq=str(self._var_get("update_check_frequency") if "update_check_frequency" in self.vars else st.get("update_check_frequency","daily"))
        st["update_check_frequency"]=freq if freq in {"daily","weekly","off"} else "daily"
        st["update_auto_install"]=bool(self._var_get("update_auto_install")) if "update_auto_install" in self.vars else bool(st.get("update_auto_install",False))
        st["start_in_tray"]=bool(self._var_get("start_in_tray")) if "start_in_tray" in self.vars else bool(st.get("start_in_tray",True))
        # Stop carrying obsolete one-product source controls in runtime settings.
        for key in ("url","hotline_enabled","ekatalog_enabled","ekatalog_url"): st.pop(key,None)
        return st

    def ui_save(self, check_now: bool = False):
        try:
            old_language=language_code(self.current_settings())
            st=self.ui_collect_settings(); save_settings(st)
            with self.settings_lock: self.settings=st
            autostart_warning=self._apply_autostart(st); self.request_reschedule(); self.refresh_targets_tree()
            if check_now: self.request_check()
            language_changed=old_language != language_code(st)
            saved_text=tr(st, "Saved. Restart the app to apply the new language." if language_changed else "Saved. Changes are active immediately.", "Збережено. Перезапусти програму, щоб застосувати нову мову." if language_changed else "Збережено. Зміни вже активні.")
            if self.telegram_status_var is not None: self.telegram_status_var.set(autostart_warning or saved_text)
            if self.save_status_var is not None: self.save_status_var.set(tr(st,"Saved ✓","Збережено ✓"))
            log(f"Settings saved: interval={st['interval_minutes']}, targets={len(st['targets'])}, telegram={st['telegram_enabled']}")
        except Exception as e:
            selected_language = "uk" if str(self._var_get("language")).strip().lower().startswith(("укр", "ukr")) else "en"
            self.show_message(tr({"language": selected_language}, f"Could not save settings: {e}", f"Не вдалося зберегти налаштування: {e}"), parent=self.root)

    def ui_open_telegram_template_editor(self):
        if not self.root:
            return
        win = tk.Toplevel(self.root)
        win.title(self.t("Telegram Template Editor", "Редактор шаблонів Telegram"))
        win.geometry(f"{ui_px(980)}x{ui_px(860)}")
        win.minsize(ui_px(800), ui_px(700))
        win.resizable(True, True)
        set_tk_window_icon(win)

        # Template Editor can be maximized like a normal desktop window.
        # F11 toggles true fullscreen; Esc leaves fullscreen.
        fullscreen_state = {"enabled": False}

        def set_editor_maximized(maximized: bool = True):
            try:
                if os.name == "nt":
                    win.state("zoomed" if maximized else "normal")
                else:
                    win.attributes("-zoomed", bool(maximized))
            except Exception:
                try:
                    if maximized:
                        win.geometry(f"{win.winfo_screenwidth()}x{win.winfo_screenheight()}+0+0")
                    else:
                        win.geometry(f"{ui_px(980)}x{ui_px(860)}")
                except Exception:
                    pass

        def toggle_editor_maximized():
            try:
                is_zoomed = str(win.state()).lower() == "zoomed"
            except Exception:
                is_zoomed = False
            set_editor_maximized(not is_zoomed)

        def toggle_editor_fullscreen(_event=None):
            fullscreen_state["enabled"] = not fullscreen_state["enabled"]
            try:
                win.attributes("-fullscreen", fullscreen_state["enabled"])
            except Exception:
                pass
            return "break"

        def leave_editor_fullscreen(_event=None):
            if fullscreen_state["enabled"]:
                fullscreen_state["enabled"] = False
                try:
                    win.attributes("-fullscreen", False)
                except Exception:
                    pass
            return "break"

        win.bind("<F11>", toggle_editor_fullscreen)
        win.bind("<Escape>", leave_editor_fullscreen)

        editor_defaults = dict(UK_DEFAULT_TELEGRAM_TEMPLATES if language_code(self.current_settings()) == "uk" else DEFAULT_TELEGRAM_TEMPLATES)
        drafts = normalize_telegram_templates(self.telegram_templates_data)
        # Untouched built-in templates open in the current UI language.
        if all(drafts.get(key) in {DEFAULT_TELEGRAM_TEMPLATES[key], UK_DEFAULT_TELEGRAM_TEMPLATES[key]} for key in DEFAULT_TELEGRAM_TEMPLATES):
            drafts = dict(editor_defaults)
        ukrainian_template_labels = {
            "change_message": "Сповіщення про зміни — усе повідомлення",
            "initial_message": "Перший знімок — усе повідомлення",
            "check_message": "TOP кожної перевірки — усе повідомлення",
            "error_message": "Помилка — усе повідомлення",
            "threshold_message": "Порогове сповіщення — усе повідомлення",
            "top_row": "Рядок TOP",
            "price_change_row": "Рядок зміни ціни",
            "new_entry_row": "Новий рядок у TOP",
            "rank_change_row": "Рядок зміни позиції",
            "out_entry_row": "Рядок виходу з TOP",
            "change_section": "Секція змін",
        }
        keys = list(TELEGRAM_TEMPLATE_LABELS.keys())
        display_labels = {k: self.t(TELEGRAM_TEMPLATE_LABELS[k], ukrainian_template_labels[k]) for k in keys}
        labels = [display_labels[k] for k in keys]
        label_to_key = {display_labels[k]: k for k in keys}
        current = {"key": keys[0]}

        outer = ttk.Frame(win, padding=12); outer.pack(fill="both", expand=True)
        top = ttk.Frame(outer); top.pack(fill="x")
        ttk.Label(top, text=self.t("Template", "Шаблон")).pack(side="left")
        selected = tk.StringVar(value=display_labels[current["key"]])
        combo = ttk.Combobox(top, textvariable=selected, values=labels, state="readonly", width=34)
        combo.pack(side="left", padx=(8, 12))
        ttk.Button(top, text=self.t("Maximize / Restore", "Розгорнути / Відновити"), command=toggle_editor_maximized).pack(side="right", padx=(8,0))
        ttk.Label(top, text=self.t("Telegram HTML is supported: <b>, <i>, <u>, <s>, <code>, <a href=…>", "Підтримується Telegram HTML: <b>, <i>, <u>, <s>, <code>, <a href=…>"), foreground="#666").pack(side="left")
        ttk.Label(top, text=self.t("F11 = fullscreen", "F11 = повний екран"), foreground="#666").pack(side="right", padx=(8,0))

        ph_var = tk.StringVar()
        ttk.Label(outer, textvariable=ph_var, foreground="#555", wraplength=930, justify="left").pack(fill="x", pady=(8, 2))
        ttk.Label(outer,text=self.t("Logic:", "Логіка:") + " {{#if has_changes}}…{{/if}} · {{#unless has_error}}…{{/unless}} · {{#each top}} {{rank}}. {{shop_link}} — {{price}} {{/each}}",foreground="#666",wraplength=1100,justify="left").pack(fill="x",pady=(0,5))

        # Optional isolated bot credentials for template tests. These are never used
        # by scheduled/real notifications; only Send Preview reads them.
        test_box = ttk.LabelFrame(outer, text=self.t("Preview bot (optional)", "Бот для попереднього перегляду (необов’язково)"), padding=8)
        test_box.pack(fill="x", pady=(2, 8))
        test_token_var = tk.StringVar(value=self.telegram_test_bot_token_data)
        test_chat_var = tk.StringVar(value=self.telegram_test_chat_id_data)
        test_status_var = tk.StringVar(value="")
        ttk.Label(test_box, text=self.t("Test Bot Token", "Токен тестового бота")).grid(row=0, column=0, sticky="w")
        ttk.Entry(test_box, textvariable=test_token_var, show="•").grid(row=0, column=1, columnspan=3, sticky="ew", padx=(10,0))
        ttk.Label(test_box, text=self.t("Test Chat ID", "ID тестового чату")).grid(row=1, column=0, sticky="w", pady=(6,0))
        ttk.Entry(test_box, textvariable=test_chat_var).grid(row=1, column=1, sticky="ew", padx=(10,8), pady=(6,0))
        ttk.Label(test_box, text=self.t("Leave blank to use the main Chat ID", "Залиш порожнім, щоб використати основний Chat ID"), foreground="#666").grid(row=1, column=2, sticky="w", pady=(6,0))
        preview_actions = ttk.Frame(test_box)
        preview_actions.grid(row=1, column=3, sticky="e", padx=(10,0), pady=(6,0))
        # Keep the test actions at the TOP of the editor so they are always visible,
        # even on shorter screens or when the lower editor area is expanded.
        ttk.Button(preview_actions, text=self.t("Detect Test Chat ID", "Знайти ID тестового чату"), command=lambda: detect_test_chat_id()).pack(side="left")
        ttk.Button(preview_actions, text=self.t("Send Preview", "Надіслати перегляд"), command=lambda: send_preview()).pack(side="left", padx=(6,0))
        ttk.Label(test_box, textvariable=test_status_var, foreground="#555").grid(row=2, column=0, columnspan=4, sticky="w", pady=(5,0))
        test_box.columnconfigure(1, weight=1)
        ttk.Label(
            test_box,
            text=self.t("Test Bot Token is used only by Send Preview. Normal Price Monitor alerts always use the main Bot Token above in Settings.", "Токен тестового бота використовується лише для попереднього перегляду. Звичайні сповіщення Price Monitor завжди використовують основний токен бота з налаштувань."),
            foreground="#666", wraplength=900, justify="left"
        ).grid(row=3, column=0, columnspan=4, sticky="w", pady=(4,0))

        # Detailed, context-sensitive placeholder browser. Double-click or Insert
        # puts the token at the current caret position.
        ph_box = ttk.LabelFrame(outer, text=self.t("Available placeholders", "Доступні змінні"), padding=6)
        ph_box.pack(fill="x", pady=(0, 8))
        ph_tree = ttk.Treeview(ph_box, columns=("token", "category", "meaning", "example"), show="headings", height=5, selectmode="browse")
        ph_tree.heading("token", text=self.t("Placeholder", "Змінна"))
        ph_tree.heading("category", text=self.t("Group", "Група"))
        ph_tree.heading("meaning", text=self.t("Meaning", "Значення"))
        ph_tree.heading("example", text=self.t("Example", "Приклад"))
        ph_tree.column("token", width=160, stretch=False)
        ph_tree.column("category", width=115, stretch=False)
        ph_tree.column("meaning", width=360, stretch=True)
        ph_tree.column("example", width=250, stretch=True)
        ph_scroll = ttk.Scrollbar(ph_box, orient="vertical", command=ph_tree.yview)
        ph_tree.configure(yscrollcommand=ph_scroll.set)
        ph_tree.grid(row=0, column=0, sticky="nsew")
        ph_scroll.grid(row=0, column=1, sticky="ns")
        ph_actions = ttk.Frame(ph_box); ph_actions.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(5,0))
        ph_detail_var = tk.StringVar(value=self.t("Select a placeholder to see what it returns.", "Вибери змінну, щоб побачити її значення."))
        ttk.Label(ph_actions, textvariable=ph_detail_var, foreground="#555").pack(side="left", fill="x", expand=True)
        ph_box.columnconfigure(0, weight=1)

        paned = ttk.Panedwindow(outer, orient="vertical"); paned.pack(fill="both", expand=True)
        edit_frame = ttk.LabelFrame(paned, text=self.t("Template editor", "Редактор шаблону"), padding=6)
        preview_frame = ttk.LabelFrame(paned, text=self.t("Live Telegram-style preview", "Попередній перегляд у стилі Telegram"), padding=6)
        paned.add(edit_frame, weight=3); paned.add(preview_frame, weight=2)

        # Rich-text helper toolbar writes Telegram HTML into the underlying template.
        toolbar = ttk.Frame(edit_frame); toolbar.pack(fill="x", pady=(0,6))
        ttk.Label(toolbar, text=self.t("Format:", "Формат:")).pack(side="left")
        editor = tk.Text(edit_frame, wrap="word", undo=True, font=("Consolas", 10), height=14)
        editor.pack(fill="both", expand=True)
        preview = tk.Text(preview_frame, wrap="word", font=("Segoe UI", 10), height=10, state="disabled", cursor="arrow")
        preview.pack(fill="both", expand=True)

        def wrap_selection(open_tag: str, close_tag: str):
            try:
                start_i = editor.index("sel.first")
                end_i = editor.index("sel.last")
                selected_text = editor.get(start_i, end_i)
                editor.delete(start_i, end_i)
                editor.insert(start_i, open_tag + selected_text + close_tag)
                editor.tag_add("sel", f"{start_i}+{len(open_tag)}c", f"{start_i}+{len(open_tag)+len(selected_text)}c")
            except tk.TclError:
                pos = editor.index("insert")
                editor.insert(pos, open_tag + close_tag)
                editor.mark_set("insert", f"{pos}+{len(open_tag)}c")
            refresh_preview()

        def insert_link_markup():
            try:
                label = editor.get("sel.first", "sel.last")
            except tk.TclError:
                label = "link text"
            url = self.ask_text(self.t("Link URL:", "URL посилання:"), initialvalue="https://", parent=win)
            if not url:
                return
            safe_attr = html.escape(url.strip(), quote=True)
            try:
                start_i = editor.index("sel.first"); end_i = editor.index("sel.last")
                editor.delete(start_i, end_i)
                markup = f'<a href="{safe_attr}">{label}</a>'
                editor.insert(start_i, markup)
            except tk.TclError:
                editor.insert("insert", f'<a href="{safe_attr}">{label}</a>')
            refresh_preview()

        def clear_selected_markup():
            try:
                start_i = editor.index("sel.first"); end_i = editor.index("sel.last")
                text = editor.get(start_i, end_i)
            except tk.TclError:
                return
            text = re.sub(r"</?(?:b|strong|i|em|u|s|strike|del|code|pre)\b[^>]*>", "", text, flags=re.I)
            text = re.sub(r"<a\b[^>]*>(.*?)</a>", r"\1", text, flags=re.I|re.S)
            editor.delete(start_i, end_i); editor.insert(start_i, text)
            refresh_preview()

        for label, ot, ct in (
            ("B", "<b>", "</b>"), ("I", "<i>", "</i>"), ("U", "<u>", "</u>"),
            ("S", "<s>", "</s>"), ("Code", "<code>", "</code>"),
        ):
            ttk.Button(toolbar, text=label, width=6, command=lambda a=ot,b=ct: wrap_selection(a,b)).pack(side="left", padx=(4,0))
        ttk.Button(toolbar, text=self.t("Link", "Посилання"), width=9, command=insert_link_markup).pack(side="left", padx=(4,0))

        def wrap_control(kind: str, token: str = ""):
            tok = token or (self.ask_text(self.t(f"{kind} variable:", f"Змінна для {kind}:"), initialvalue="has_changes", parent=win) or "")
            tok = re.sub(r"[^A-Za-z0-9_]", "", str(tok or ""))
            if not tok: return
            try:
                a=editor.index("sel.first"); b=editor.index("sel.last"); body=editor.get(a,b); editor.delete(a,b)
            except tk.TclError:
                a=editor.index("insert"); body=""
            opener=f"{{{{#{kind} {tok}}}}}"; closer=f"{{{{/{kind}}}}}"; editor.insert(a,opener+body+closer); refresh_preview()
        ttk.Button(toolbar,text="If…",width=6,command=lambda:wrap_control("if")).pack(side="left",padx=(8,0))
        ttk.Button(toolbar,text="Unless…",width=8,command=lambda:wrap_control("unless")).pack(side="left",padx=(4,0))
        ttk.Button(toolbar,text="Each TOP",width=9,command=lambda:wrap_control("each","top")).pack(side="left",padx=(4,0))
        ttk.Button(toolbar, text=self.t("Clear markup", "Очистити формат"), command=clear_selected_markup).pack(side="left", padx=(8,0))
        ttk.Button(toolbar, text=self.t("Undo", "Скасувати"), command=lambda: editor.event_generate("<<Undo>>")).pack(side="right", padx=(4,0))
        ttk.Button(toolbar, text=self.t("Redo", "Повторити"), command=lambda: editor.event_generate("<<Redo>>")).pack(side="right")
        validation_var = tk.StringVar(value=self.t("Template OK", "Шаблон справний"))
        ttk.Label(toolbar, textvariable=validation_var, foreground="#555").pack(side="right", padx=(8,8))

        def _shortcut_wrap(_event, open_tag, close_tag):
            wrap_selection(open_tag, close_tag); return "break"
        editor.bind("<Control-b>", lambda e: _shortcut_wrap(e, "<b>", "</b>"))
        editor.bind("<Control-i>", lambda e: _shortcut_wrap(e, "<i>", "</i>"))
        editor.bind("<Control-u>", lambda e: _shortcut_wrap(e, "<u>", "</u>"))
        editor.bind("<Control-k>", lambda e: (insert_link_markup(), "break")[1])

        # Editor syntax highlighting (markup vs placeholders) is visual only.
        editor.tag_configure("syntax_html", foreground="#1464a5")
        editor.tag_configure("syntax_placeholder", foreground="#7a3e9d")

        def highlight_editor_syntax():
            for tag in ("syntax_html", "syntax_placeholder"):
                editor.tag_remove(tag, "1.0", "end")
            text = editor.get("1.0", "end-1c")
            for m in re.finditer(r"</?[A-Za-z][^>]*>", text):
                editor.tag_add("syntax_html", f"1.0+{m.start()}c", f"1.0+{m.end()}c")
            for m in re.finditer(r"\{\{(?:[#/]?(?:if|unless|each)\s+)?[A-Za-z0-9_]+\}\}|\{\{/(?:if|unless|each)\}\}", text):
                editor.tag_add("syntax_placeholder", f"1.0+{m.start()}c", f"1.0+{m.end()}c")

        def _preview_font_tag(styles: tuple[bool,bool,bool,bool,bool,bool]):
            b, i, u, strike, code, link = styles
            tag = "fmt_" + "".join("1" if x else "0" for x in styles)
            if tag not in preview.tag_names():
                try:
                    base = tkfont.Font(font=preview.cget("font")) if tkfont else None
                    if base:
                        f = tkfont.Font(font=base)
                        if b: f.configure(weight="bold")
                        if i: f.configure(slant="italic")
                        if code: f.configure(family="Consolas")
                        preview.tag_configure(tag, font=f, underline=1 if (u or link) else 0, overstrike=1 if strike else 0)
                        # Keep a Python reference so Tk does not GC dynamically-created fonts.
                        if not hasattr(preview, "_pm_fonts"): preview._pm_fonts = {}  # type: ignore[attr-defined]
                        preview._pm_fonts[tag] = f  # type: ignore[attr-defined]
                    else:
                        preview.tag_configure(tag, underline=1 if (u or link) else 0, overstrike=1 if strike else 0)
                    if link:
                        preview.tag_configure(tag, foreground="#0563C1")
                except Exception:
                    pass
            return tag

        class TelegramPreviewParser(HTMLParser):
            def __init__(self):
                super().__init__(convert_charrefs=True)
                self.stack: list[tuple[str, str]] = []
                self.link_no = 0
            def handle_starttag(self, tag, attrs):
                tag = tag.lower()
                if tag == "br":
                    preview.insert("end", "\n"); return
                href = ""
                if tag == "a":
                    href = dict(attrs).get("href", "") or ""
                if tag in ("b","strong","i","em","u","s","strike","del","code","pre","a"):
                    self.stack.append((tag, href))
                    if tag == "pre" and preview.index("end-1c") != "1.0": preview.insert("end", "\n")
            def handle_endtag(self, tag):
                tag = tag.lower()
                for idx in range(len(self.stack)-1, -1, -1):
                    if self.stack[idx][0] == tag:
                        self.stack.pop(idx); break
                if tag == "pre": preview.insert("end", "\n")
            def handle_data(self, data):
                if not data: return
                tags = [x[0] for x in self.stack]
                href = next((x[1] for x in reversed(self.stack) if x[0] == "a" and x[1]), "")
                styles = (
                    any(x in tags for x in ("b","strong")),
                    any(x in tags for x in ("i","em")),
                    "u" in tags,
                    any(x in tags for x in ("s","strike","del")),
                    any(x in tags for x in ("code","pre")),
                    bool(href),
                )
                style_tag = _preview_font_tag(styles)
                if href:
                    self.link_no += 1
                    link_tag = f"preview_link_{self.link_no}"
                    preview.tag_configure(link_tag, foreground="#0563C1", underline=1)
                    preview.tag_bind(link_tag, "<Button-1>", lambda _e, u=href: webbrowser.open(u))
                    preview.tag_bind(link_tag, "<Enter>", lambda _e: preview.configure(cursor="hand2"))
                    preview.tag_bind(link_tag, "<Leave>", lambda _e: preview.configure(cursor="arrow"))
                    preview.insert("end", data, (style_tag, link_tag))
                else:
                    preview.insert("end", data, (style_tag,))

        def save_current_to_drafts():
            drafts[current["key"]] = editor.get("1.0", "end-1c")[:12000]

        def refresh_preview(*_):
            try:
                key = current["key"]
                txt = editor.get("1.0", "end-1c")
                allowed = set(available_placeholder_names(key))
                used = set(re.findall(r"\{\{([A-Za-z0-9_]+)\}\}", txt))
                unknown = sorted(used - allowed)
                validation_var.set(self.t("Unknown: ", "Невідомі: ") + ", ".join("{{" + x + "}}" for x in unknown) if unknown else self.t("Template OK", "Шаблон справний"))
                html_preview = render_template_preview(key, txt, drafts | {key: txt})
                preview.configure(state="normal")
                preview.delete("1.0", "end")
                TelegramPreviewParser().feed(html_preview)
                preview.configure(state="disabled")
                highlight_editor_syntax()
            except Exception as e:
                preview.configure(state="normal")
                preview.delete("1.0", "end")
                preview.insert("1.0", self.t(f"Preview error: {e}", f"Помилка попереднього перегляду: {e}"))
                preview.configure(state="disabled")

        def available_placeholder_names(key: str) -> list[str]:
            raw = TELEGRAM_TEMPLATE_PLACEHOLDERS.get(key, "")
            return re.findall(r"\{\{([A-Za-z0-9_]+)\}\}", raw)

        def refresh_placeholder_browser(key: str):
            for iid in ph_tree.get_children():
                ph_tree.delete(iid)
            names = available_placeholder_names(key)
            for name in names:
                category, meaning, example = TELEGRAM_PLACEHOLDER_DESCRIPTIONS.get(name, ("Other", "Template value", ""))
                ph_tree.insert("", "end", iid=name, values=("{{" + name + "}}", category, meaning, example))
            ph_var.set(self.t(f"{len(names)} placeholders available for this template. Double-click one or press Insert placeholder.", f"Доступних змінних для цього шаблону: {len(names)}. Двічі клацни змінну або натисни «Вставити змінну»."))
            ph_detail_var.set(self.t("Select a placeholder to see its meaning and example.", "Вибери змінну, щоб побачити її значення та приклад."))

        def selected_placeholder_name() -> str:
            sel = ph_tree.selection()
            if not sel:
                return ""
            return str(sel[0])

        def insert_selected_placeholder(_event=None):
            name = selected_placeholder_name()
            if not name:
                return "break" if _event else None
            editor.insert("insert", "{{" + name + "}}")
            editor.focus_set()
            refresh_preview()
            return "break" if _event else None

        def placeholder_selected(_event=None):
            name = selected_placeholder_name()
            if not name:
                return
            category, meaning, example = TELEGRAM_PLACEHOLDER_DESCRIPTIONS.get(name, ("Other", "Template value", ""))
            ph_detail_var.set(self.t(f"{{{{{name}}}}} · {category} · {meaning} · Example: {example}", f"{{{{{name}}}}} · {category} · {meaning} · Приклад: {example}"))

        ttk.Button(ph_actions, text=self.t("Insert placeholder", "Вставити змінну"), command=insert_selected_placeholder).pack(side="right", padx=(8,0))
        ph_tree.bind("<<TreeviewSelect>>", placeholder_selected)
        ph_tree.bind("<Double-1>", insert_selected_placeholder)

        def load_key(key: str):
            current["key"] = key
            editor.delete("1.0", "end")
            editor.insert("1.0", drafts.get(key, editor_defaults[key]))
            refresh_placeholder_browser(key)
            refresh_preview()

        def on_select(_event=None):
            save_current_to_drafts()
            key = label_to_key.get(selected.get(), keys[0])
            load_key(key)

        def reset_current():
            key = current["key"]
            drafts[key] = editor_defaults[key]
            load_key(key)

        def reset_all():
            if not self.ask_yes_no(self.t("Reset all Telegram templates to defaults?", "Скинути всі шаблони Telegram до стандартних?"), parent=win):
                return
            drafts.clear(); drafts.update(editor_defaults)
            load_key(current["key"])

        def apply_and_close():
            save_current_to_drafts()
            self.telegram_templates_data = normalize_telegram_templates(drafts)
            self.telegram_test_bot_token_data = test_token_var.get().strip()
            self.telegram_test_chat_id_data = test_chat_var.get().strip()
            self.mark_settings_dirty()
            if self.telegram_status_var is not None:
                self.telegram_status_var.set(self.t("Telegram templates changed — press Save settings", "Шаблони Telegram змінено — натисни «Зберегти налаштування»"))
            win.destroy()

        def detect_test_chat_id():
            token = test_token_var.get().strip() or str(self._var_get("telegram_bot_token")).strip()
            if not token:
                self.show_message(self.t("Enter a Test Bot Token or the main Bot Token.", "Введи токен тестового бота або основний токен бота."), parent=win)
                return
            try:
                cid = telegram_detect_chat_id(token)
                test_chat_var.set(cid)
                test_status_var.set(self.t(f"Test Chat ID detected: {cid} ✅", f"ID тестового чату знайдено: {cid} ✅"))
            except Exception as e:
                test_status_var.set(self.t(f"Detection failed: {e}", f"Не вдалося визначити ID: {e}"))

        def send_preview():
            save_current_to_drafts()
            key = current["key"]
            msg = render_template_preview(key, drafts[key], drafts)
            test_token = test_token_var.get().strip()
            test_cid = test_chat_var.get().strip()
            token = test_token or str(self._var_get("telegram_bot_token")).strip()
            cid = test_cid or str(self._var_get("telegram_chat_id")).strip()
            if not token or not cid:
                self.show_message(self.t("Bot Token and Chat ID are required. Set the test values or use the main values.", "Потрібні токен бота та Chat ID. Задай тестові значення або використай основні."), parent=win)
                return
            try:
                telegram_send(token, cid, msg)
                mode = self.t("test bot", "тестового бота") if test_token else self.t("main bot", "основного бота")
                test_status_var.set(self.t(f"Preview sent via {mode} ✅", f"Попередній перегляд надіслано через {mode} ✅"))
                if self.telegram_status_var is not None:
                    self.telegram_status_var.set(self.t(f"Template preview sent via {mode} ✅", f"Попередній перегляд шаблону надіслано через {mode} ✅"))
            except Exception as e:
                test_status_var.set(self.t(f"Preview failed: {e}", f"Не вдалося надіслати перегляд: {e}"))
                self.show_message(self.t(f"Telegram preview failed:\n{e}", f"Не вдалося надіслати попередній перегляд у Telegram:\n{e}"), parent=win)

        # Named snapshots of the complete Telegram template set. They are stored
        # under portable data/template_versions and are therefore automatically
        # included in Diagnostics -> Backup all data.
        version_map: dict[str, Path] = {}
        version_selected = tk.StringVar(value="")
        version_status = tk.StringVar(value="")

        def refresh_template_versions(select_path: Optional[Path] = None):
            version_map.clear()
            values: list[str] = []
            wanted = None
            for item in list_telegram_template_versions():
                created = str(item.get("created_at", "")).replace(" +", " ")
                label = f"{item['name']}  ·  {created or item['path'].stem}"
                # Avoid label collisions while preserving readable names.
                base_label = label
                suffix = 2
                while label in version_map:
                    label = f"{base_label} ({suffix})"
                    suffix += 1
                values.append(label)
                version_map[label] = Path(item["path"])
                if select_path is not None and Path(item["path"]) == Path(select_path):
                    wanted = label
            version_combo.configure(values=values)
            if wanted:
                version_selected.set(wanted)
            elif values and version_selected.get() not in version_map:
                version_selected.set(values[0])
            elif not values:
                version_selected.set("")

        def selected_template_version_path() -> Optional[Path]:
            return version_map.get(version_selected.get())

        def save_template_version():
            save_current_to_drafts()
            default_name = datetime.now().strftime("Templates %Y-%m-%d %H-%M")
            name = self.ask_text(self.t("Template version name:", "Назва версії шаблонів:"), initialvalue=default_name, parent=win)
            if not name:
                return
            try:
                path = save_telegram_template_version(name, drafts)
                refresh_template_versions(path)
                version_status.set(self.t(f"Saved: {path.name} ✅", f"Збережено: {path.name} ✅"))
                log(f"Telegram template version saved: {path}")
            except Exception as e:
                self.show_message(self.t(f"Could not save the template version:\n{e}", f"Не вдалося зберегти версію шаблонів:\n{e}"), parent=win)

        def load_template_version():
            path = selected_template_version_path()
            if not path:
                return
            try:
                data = read_telegram_template_version(path)
                if not self.ask_yes_no(self.t(f"Load version ‘{data['name']}’ into the editor?\n\nCurrent unapplied editor changes will be replaced.", f"Завантажити версію «{data['name']}» у редактор?\n\nПоточні незастосовані зміни в редакторі буде замінено."), parent=win):
                    return
                drafts.clear(); drafts.update(data["templates"])
                load_key(current["key"])
                version_status.set(self.t(f"Loaded: {data['name']} — press Apply, then Save settings", f"Завантажено: {data['name']} — натисни «Застосувати», потім «Зберегти налаштування»"))
                log(f"Telegram template version loaded into editor: {path.name}")
            except Exception as e:
                self.show_message(self.t(f"Could not load the template version:\n{e}", f"Не вдалося завантажити версію шаблонів:\n{e}"), parent=win)

        def rename_template_version():
            path = selected_template_version_path()
            if not path:
                return
            try:
                data = read_telegram_template_version(path)
                name = self.ask_text(self.t("New version name:", "Нова назва версії:"), initialvalue=data["name"], parent=win)
                if not name:
                    return
                rename_telegram_template_version(path, name)
                refresh_template_versions(path)
                version_status.set(self.t(f"Renamed to: {_clean_template_version_name(name)} ✅", f"Перейменовано на: {_clean_template_version_name(name)} ✅"))
            except Exception as e:
                self.show_message(self.t(f"Could not rename the template version:\n{e}", f"Не вдалося перейменувати версію шаблонів:\n{e}"), parent=win)

        def delete_template_version():
            path = selected_template_version_path()
            if not path:
                return
            try:
                data = read_telegram_template_version(path)
                if not self.ask_yes_no(self.t(f"Delete version ‘{data['name']}’?", f"Видалити версію «{data['name']}»?"), parent=win):
                    return
                path.unlink(missing_ok=True)
                refresh_template_versions()
                version_status.set(self.t(f"Deleted: {data['name']}", f"Видалено: {data['name']}"))
                log(f"Telegram template version deleted: {path.name}")
            except Exception as e:
                self.show_message(self.t(f"Could not delete the template version:\n{e}", f"Не вдалося видалити версію шаблонів:\n{e}"), parent=win)

        def open_template_versions_folder():
            try:
                TEMPLATE_VERSIONS_DIR.mkdir(parents=True, exist_ok=True)
                if os.name == "nt": os.startfile(TEMPLATE_VERSIONS_DIR)  # type: ignore[attr-defined]
                else: subprocess.Popen(["xdg-open", str(TEMPLATE_VERSIONS_DIR)])
            except Exception as e:
                self.show_message(self.t(f"Could not open the template versions folder: {e}", f"Не вдалося відкрити папку версій шаблонів: {e}"), parent=win)

        versions_box = ttk.LabelFrame(outer, text=self.t("Template versions / backups", "Версії шаблонів / резервні копії"), padding=8)
        versions_box.pack(fill="x", pady=(8,0))
        version_combo = ttk.Combobox(versions_box, textvariable=version_selected, state="readonly")
        version_combo.pack(side="left", fill="x", expand=True)
        ttk.Button(versions_box, text=self.t("Save version", "Зберегти версію"), command=save_template_version).pack(side="left", padx=(6,0))
        ttk.Button(versions_box, text=self.t("Load", "Завантажити"), command=load_template_version).pack(side="left", padx=(6,0))
        ttk.Button(versions_box, text=self.t("Rename", "Перейменувати"), command=rename_template_version).pack(side="left", padx=(6,0))
        ttk.Button(versions_box, text=self.t("Delete", "Видалити"), command=delete_template_version).pack(side="left", padx=(6,0))
        ttk.Button(versions_box, text=self.t("Folder", "Папка"), command=open_template_versions_folder).pack(side="left", padx=(6,0))
        ttk.Label(outer, textvariable=version_status, foreground="#555").pack(fill="x", pady=(3,0))
        refresh_template_versions()

        combo.bind("<<ComboboxSelected>>", on_select)
        editor.bind("<KeyRelease>", refresh_preview)
        buttons = ttk.Frame(outer); buttons.pack(fill="x", pady=(10,0))
        ttk.Button(buttons, text=self.t("Reset current", "Скинути поточний"), command=reset_current).pack(side="left")
        ttk.Button(buttons, text=self.t("Reset all", "Скинути всі"), command=reset_all).pack(side="left", padx=(6,0))
        ttk.Button(buttons, text=self.t("Cancel", "Скасувати"), command=win.destroy).pack(side="right")
        ttk.Button(buttons, text=self.t("Apply", "Застосувати"), command=apply_and_close).pack(side="right", padx=(0,8))
        ttk.Label(outer, text=self.t("Tip: delete {{top}} from Change alert if you want only the changed rows. Save version stores the WHOLE template set in data\\template_versions. Full Backup all data includes active templates, every saved template version, and Test Bot settings.", "Порада: видали {{top}} зі сповіщення про зміни, якщо потрібні лише змінені рядки. «Зберегти версію» зберігає ВЕСЬ набір шаблонів у data\\template_versions. Повна резервна копія містить активні шаблони, усі збережені версії та налаштування тестового бота."), foreground="#666", wraplength=930).pack(fill="x", pady=(8,0))
        load_key(keys[0])
        try: win.grab_set()
        except Exception: pass

    def ui_detect_chat_id(self):
        token=str(self._var_get("telegram_bot_token")).strip()
        if not token:
            self.telegram_status_var.set(self.t("Enter the bot token first","Спочатку введи токен бота")); return
        self.telegram_status_var.set(self.t("Looking for the chat…","Шукаю чат…"))
        def done(cid,error):
            if error is not None: self.telegram_status_var.set(self.t(f"Error: {error}",f"Помилка: {error}")); return
            self.vars["telegram_chat_id"].set(cid)  # type: ignore[attr-defined]
            self.telegram_status_var.set(self.t(f"Chat ID detected: {cid}",f"Chat ID знайдено: {cid}"))
        self.run_in_background(lambda:telegram_detect_chat_id(token),done)

    def ui_test_telegram(self):
        token=str(self._var_get("telegram_bot_token")).strip(); cid=str(self._var_get("telegram_chat_id")).strip()
        if not token or not cid:
            self.telegram_status_var.set(self.t("Enter the bot token and chat ID first","Спочатку введи токен бота й chat ID")); return
        message=f"{tg_bold(f'✅ {DISPLAY_NAME} v{APP_VERSION}')}: "+self.t("Telegram works","Telegram працює")
        self.telegram_status_var.set(self.t("Sending…","Надсилаю…"))
        def done(_parts,error):
            self.telegram_status_var.set(self.t("Test message sent ✅","Тестове повідомлення надіслано ✅") if error is None else self.t(f"Error: {error}",f"Помилка: {error}"))
        self.run_in_background(lambda:telegram_send(token,cid,message),done)

    def _enforce_main_normal_size(self, _event=None):
        """Keep restored mode fixed while still allowing native Maximize.

        Tk disables the Windows maximize button when ``resizable(False, False)``
        is used.  We leave resizing enabled at the window-manager level, but
        snap any normal-state resize back to the compact design size.  Maximized
        and F11 fullscreen states are never constrained.
        """
        if not self.root or self._main_fullscreen:
            return
        try:
            if str(self.root.state()) != "normal":
                return
            fixed_w, fixed_h = getattr(self, "_normal_fixed_size", (1020, 720))
            if self.root.winfo_width() == fixed_w and self.root.winfo_height() == fixed_h:
                return
            if getattr(self, "_normal_size_guard_pending", False):
                return
            self._normal_size_guard_pending = True
            x, y = self.root.winfo_x(), self.root.winfo_y()
            def _restore():
                try:
                    if self.root and str(self.root.state()) == "normal" and not self._main_fullscreen:
                        self.root.geometry(f"{fixed_w}x{fixed_h}+{x}+{y}")
                finally:
                    self._normal_size_guard_pending = False
            # Delay slightly so a native Maximize click has time to switch the
            # window state to "zoomed" before we decide whether to snap back.
            self.root.after(140, _restore)
        except Exception:
            self._normal_size_guard_pending = False

    def toggle_main_fullscreen(self, _event=None):
        if not self.root:
            return "break"
        try:
            self._main_fullscreen = not bool(getattr(self, "_main_fullscreen", False))
            self.root.attributes("-fullscreen", self._main_fullscreen)
        except Exception as e:
            log(f"Could not toggle fullscreen: {e}")
        return "break"

    def exit_main_fullscreen(self, _event=None):
        if not self.root:
            return "break"
        if bool(getattr(self, "_main_fullscreen", False)):
            try:
                self._main_fullscreen = False
                self.root.attributes("-fullscreen", False)
            except Exception as e:
                log(f"Could not exit fullscreen: {e}")
        return "break"

    def _native_window_handle(self) -> int:
        if not self.root or os.name != "nt":
            return 0
        try:
            self.root.update_idletasks()
            child = int(self.root.winfo_id())
            return int(ctypes.windll.user32.GetParent(child) or child)
        except Exception:
            return 0

    def show_window(self):
        if not self.root:
            return
        try:
            self.root.deiconify()
            if os.name == "nt":
                hwnd = self._native_window_handle()
                if hwnd:
                    ctypes.windll.user32.ShowWindow(hwnd, 5)  # SW_SHOW
                    ctypes.windll.user32.SetForegroundWindow(hwnd)
            set_tk_window_icon(self.root)
            self.root.lift()
            self.root.attributes("-topmost", True)
            self.root.after(200, lambda: self.root.attributes("-topmost", False))
        except Exception as e:
            log(f"Could not show settings window: {e}")

    def hide_window(self):
        """Hide the settings window completely; no taskbar/panel button remains."""
        if not self.root:
            return
        try:
            self.root.withdraw()
            self.root.update_idletasks()
            if os.name == "nt":
                hwnd = self._native_window_handle()
                if hwnd:
                    ctypes.windll.user32.ShowWindow(hwnd, 0)  # SW_HIDE
        except Exception as e:
            log(f"Could not hide settings window: {e}")

    def process_ui_queue(self):
        # One failing handler must not stop the queue: tray Open and Exit go through it as well.
        while True:
            try: item=self.ui_queue.get_nowait()
            except queue.Empty: break
            try:
                kind=item[0]
                if kind=="show": self.show_window()
                elif kind=="show_main":
                    self.show_window()
                    try:
                        if self.main_notebook is not None:
                            self.main_notebook.select(0)
                    except Exception:
                        pass
                elif kind=="show_settings":
                    self.show_window()
                    try:
                        if self.main_notebook is not None:
                            self.main_notebook.select(1)
                    except Exception:
                        pass
                elif kind=="exit": self.root.quit()
                elif kind=="status" and self.status_var is not None: self.status_var.set(item[1])
                elif kind=="last_success" and self.last_var is not None: self.last_var.set(item[1])
                elif kind=="last_error" and self.last_error_var is not None: self.last_error_var.set(compact_error_string(item[1],260))
                elif kind=="last_error_time" and self.last_error_time_var is not None: self.last_error_time_var.set(item[1])
                elif kind=="next_check": self.next_check_ts=item[1]
                elif kind=="telegram_status" and self.telegram_status_var is not None: self.telegram_status_var.set(item[1])
                elif kind=="refresh_products": self.refresh_targets_tree()
                elif kind=="update_state" and getattr(self,"ui",None) is not None:
                    self.ui.refresh_update_state(); self.ui.maybe_popup_update()
                elif kind=="show_update" and getattr(self,"ui",None) is not None:
                    self.ui.open_update_dialog(self.ui._latest_update())
                elif kind=="ui_call": item[1]()
            except Exception as e:
                log(f"UI update '{item[0]}' failed: {e}\n{traceback.format_exc()}")
        if self.root: self.root.after(250 if self._window_visible() else 1000,self.process_ui_queue)

    def update_countdown(self):
        if self.next_var is not None and self._window_visible():
            if self.next_check_ts:
                seconds=max(0,int(self.next_check_ts-time.time())); m,sec=divmod(seconds,60); h,m=divmod(m,60); self.next_var.set(f"{h:02d}:{m:02d}:{sec:02d}" if h else f"{m:02d}:{sec:02d}")
            else: self.next_var.set("—")
        if self.root: self.root.after(1000,self.update_countdown)

    def run(self):
        log(f"{DISPLAY_NAME} v{APP_VERSION} started; data dir={APP_DIR}")
        try: save_settings(self.current_settings()); set_autostart(bool(self.current_settings().get("autostart",True)))
        except Exception as e: log(f"Initial settings/autostart failed: {e}")
        if IS_FROZEN and pm_update is not None:
            try:
                if pm_update.cleanup_old_binaries(Path(sys.executable)): log("Removed the previous EXE left by an update")
            except Exception as e: log(f"Old EXE cleanup skipped: {e}")
        self.build_gui(); threading.Thread(target=self.start_tray,name="tray-icon",daemon=True).start(); threading.Thread(target=self.worker,name="price-monitor",daemon=True).start()
        threading.Thread(target=self.update_worker,name="update-check",daemon=True).start()
        try: self.root.mainloop()
        finally:
            self.stop_event.set(); self.wake_event.set()
            try: self.icon.stop()
            except Exception: pass
            try: self.root.destroy()
            except Exception: pass
            log(f"{DISPLAY_NAME} stopped")


_INSTANCE_MUTEX_HANDLE = None

def acquire_single_instance() -> bool:
    global _INSTANCE_MUTEX_HANDLE
    if os.name != "nt": return True
    try:
        # Plain windll calls may lose the error code between two calls; use_last_error keeps it.
        k = ctypes.WinDLL("kernel32", use_last_error=True)
        k.CreateMutexW.restype = ctypes.c_void_p
        ctypes.set_last_error(0)
        handle = k.CreateMutexW(None, False, "Local\\HotlineEcoFlowMonitor_v1")
        if not handle: return True
        _INSTANCE_MUTEX_HANDLE = handle
        if ctypes.get_last_error() == 183:
            try:
                settings = load_settings()
                msg = tr(settings, f"{DISPLAY_NAME} is already running. Check the system tray (^).", f"{DISPLAY_NAME} уже запущено. Перевір системний трей (^).")
                ctypes.windll.user32.MessageBoxW(None, msg, DISPLAY_NAME, 0x40)
            except Exception: pass
            return False
        return True
    except Exception as e:
        log(f"Single-instance warning: {e}")
        return True


def _self_test_imaging() -> bool:
    """Pillow operations the app relies on: tray icon (ICO for pystray) and anti-aliased UI images."""
    try:
        import io
        buf = io.BytesIO()
        create_icon().save(buf, format="ICO")
        create_icon(badge=True).save(buf, format="ICO")
        img = Image.new("RGBA", (136, 80), (255, 255, 255, 255))
        ImageDraw.Draw(img).rounded_rectangle([4, 4, 130, 76], radius=36, fill=(37, 99, 235, 255))
        img.resize((34, 20), Image.LANCZOS)
        chart_ok = pm_ui is None or pm_ui.render_chart_image(
            240, 120, (40, 10, 230, 100), [20, 60, 100], [("#EA7A1A", [(40, 30), (120, 70), (230, 50)]), ("#2563EB", [(40, 60), (230, 90)])],
            as_photo=False) is not None
        if not chart_ok:
            log("Self-test imaging failed: price chart could not be drawn")
        return buf.tell() > 0 and chart_ok
    except Exception as e:
        log(f"Self-test imaging failed: {e}")
        return False


def _self_test_playwright_driver() -> bool:
    """Start and stop the bundled Playwright driver (no browser launch, no network)."""
    try:
        p = sync_playwright().start()
        p.stop()
        return True
    except Exception as e:
        log(f"Self-test Playwright driver failed: {e}")
        return False


def run_packaged_self_test() -> int:
    """Validate packaged resources and migrations without starting GUI/network work."""
    settings = load_settings()
    save_settings(settings)
    payload = {
        "ok": True,
        "app_version": APP_VERSION,
        "program_dir": str(PROGRAM_DIR),
        "work_dir": str(WORK_DIR),
        "data_dir": str(APP_DIR),
        "default_settings_present": BUNDLED_SETTINGS_FILE.exists(),
        "icon_present": APP_ICON_ICO.exists(),
        "templates_current": settings.get("telegram_templates", {}).get("check_message") in {DEFAULT_TELEGRAM_TEMPLATES["check_message"], UK_DEFAULT_TELEGRAM_TEMPLATES["check_message"]},
        "browser_channel": settings.get("browser_channel"),
        "browser_headless": settings.get("browser_headless"),
        "source_retry_count": settings.get("source_retry_count"),
        "ui_module_present": pm_ui is not None,
        "updater_present": pm_update is not None,
        "update_check_frequency": settings.get("update_check_frequency"),
        "imaging_ok": _self_test_imaging(),
        "playwright_driver_ok": _self_test_playwright_driver(),
    }
    (APP_DIR / "self-test.json").write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    return 0 if all((payload["default_settings_present"], payload["icon_present"], payload["templates_current"], payload["ui_module_present"], payload["updater_present"], payload["imaging_ok"], payload["playwright_driver_ok"])) else 1


if __name__ == "__main__":
    enable_dpi_awareness()
    if "--self-test" in sys.argv:
        raise SystemExit(run_packaged_self_test())
    if acquire_single_instance():
        MonitorApp().run()
