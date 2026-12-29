from __future__ import annotations

import csv
import hashlib
import json
import re
from collections import deque
from datetime import datetime, time as dtime
from pathlib import Path
from typing import Any, Iterable

PRODUCT_DEFAULTS = {
    "enabled": True,
    "notify": True,
    "folder": "",
    "tags": [],
    "interval_minutes": None,
    "target_price": None,
    "notify_drop_abs": 0,
    "notify_drop_percent": 0.0,
    "notify_new_low": True,
    "confirm_top_checks": 2,
    "anomaly_percent": 40.0,
    "verify_suspicious": True,
    "verification_delay_seconds": 30,
    "template_version": "",
}


def product_name_key(name: str) -> str:
    s = str(name or "").strip().lower()
    s = re.sub(r"\([^)]*\)", " ", s)
    s = re.sub(r"\b(fd\w[\w-]*)\b", " ", s)  # model suffixes often only appear on Hotline
    s = re.sub(r"[^\w\d]+", " ", s, flags=re.UNICODE)
    return re.sub(r"\s+", " ", s).strip()


def product_id_for_name(name: str) -> str:
    key = product_name_key(name) or str(name or "product").strip().lower()
    return "p_" + hashlib.sha1(key.encode("utf-8", errors="ignore")).hexdigest()[:14]


def parse_price(value: Any) -> int:
    """Whole hryvnias from user input: 55000, "55 000", "55.000", "55,000" and "55 000,50" all work."""
    if isinstance(value, (int, float)):
        try: return max(0, int(value))
        except (ValueError, OverflowError): return 0
    text = re.sub(r"[^0-9.,-]", "", str(value or "")).rstrip(".,-")
    grouped = re.fullmatch(r"([1-9]\d{0,2}(?:[.,]\d{3})+)(?:[.,]\d{1,2})?", text)
    if grouped:
        return int(re.sub(r"\D", "", grouped.group(1)))
    try: return max(0, int(float(text.replace(",", ".") or 0)))
    except (ValueError, OverflowError): return 0


def normalize_product(raw: dict[str, Any], fallback_name: str = "Product") -> dict[str, Any]:
    name = str(raw.get("name") or fallback_name).strip()[:120] or "Product"
    out = dict(PRODUCT_DEFAULTS)
    out.update(raw if isinstance(raw, dict) else {})
    out["id"] = str(out.get("id") or product_id_for_name(name)).strip()
    out["name"] = name
    out["enabled"] = bool(out.get("enabled", True))
    out["notify"] = bool(out.get("notify", True))
    out["folder"] = str(out.get("folder") or "").strip()[:80]
    tags = out.get("tags", [])
    if isinstance(tags, str):
        tags = [x.strip() for x in re.split(r"[,;]", tags) if x.strip()]
    out["tags"] = list(dict.fromkeys(str(x).strip()[:50] for x in (tags if isinstance(tags, list) else []) if str(x).strip()))
    interval = out.get("interval_minutes")
    try:
        out["interval_minutes"] = None if interval in (None, "", 0, "0") else max(0.5, min(float(interval), 43200.0))
    except Exception:
        out["interval_minutes"] = None
    out["target_price"] = parse_price(out.get("target_price")) or None
    out["notify_drop_abs"] = parse_price(out.get("notify_drop_abs"))
    try: out["notify_drop_percent"] = max(0.0, float(str(out.get("notify_drop_percent") or 0).replace(",", ".")))
    except Exception: out["notify_drop_percent"] = 0.0
    try: out["confirm_top_checks"] = max(1, min(int(out.get("confirm_top_checks") or 1), 10))
    except Exception: out["confirm_top_checks"] = 2
    try:
        anomaly = float(str(out.get("anomaly_percent") if out.get("anomaly_percent") is not None else 40).replace(",", "."))
        out["anomaly_percent"] = 0.0 if anomaly <= 0 else max(5.0, min(anomaly, 95.0))
    except Exception: out["anomaly_percent"] = 40.0
    out["verify_suspicious"] = bool(out.get("verify_suspicious", True))
    try: out["verification_delay_seconds"] = max(5, min(int(out.get("verification_delay_seconds") or 30), 300))
    except Exception: out["verification_delay_seconds"] = 30
    out["notify_new_low"] = bool(out.get("notify_new_low", True))
    out["template_version"] = str(out.get("template_version") or "").strip()
    return out


def ensure_product_model(targets: list[dict[str, Any]], raw_products: Any) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    products_by_id: dict[str, dict[str, Any]] = {}
    explicitly_configured: set[str] = set()
    if isinstance(raw_products, list):
        for raw in raw_products:
            if not isinstance(raw, dict):
                continue
            p = normalize_product(raw)
            products_by_id[p["id"]] = p
            explicitly_configured.add(p["id"])

    # Existing explicit product_id wins. Legacy targets are grouped by their display name.
    name_to_pid: dict[str, str] = {}
    for p in products_by_id.values():
        name_to_pid[product_name_key(p["name"])] = p["id"]

    normalized_targets: list[dict[str, Any]] = []
    for t in targets:
        item = dict(t)
        name = str(item.get("name") or "Product").strip() or "Product"
        pid = str(item.get("product_id") or "").strip()
        if not pid:
            key = product_name_key(name)
            pid = name_to_pid.get(key) or product_id_for_name(name)
        if pid not in products_by_id:
            products_by_id[pid] = normalize_product({
                "id": pid,
                "name": name,
                "enabled": bool(item.get("enabled", True)),
                "notify": bool(item.get("notify", True)),
            }, name)
            name_to_pid[product_name_key(name)] = pid
        item["product_id"] = pid
        item["name"] = products_by_id[pid]["name"]
        normalized_targets.append(item)

    used = {str(t.get("product_id")) for t in normalized_targets}
    for pid in used:
        if pid in products_by_id and pid not in explicitly_configured:
            srcs = [t for t in normalized_targets if str(t.get("product_id")) == pid]
            products_by_id[pid]["enabled"] = any(bool(t.get("enabled", True)) for t in srcs)
            products_by_id[pid]["notify"] = any(bool(t.get("notify", True)) for t in srcs)
    # A product whose last source was removed keeps its thresholds, tags and name.
    products = [p for pid, p in products_by_id.items() if pid in used or pid in explicitly_configured]
    products.sort(key=lambda p: (p.get("folder", "").lower(), p.get("name", "").lower()))
    return normalized_targets, products


def product_map(products: Iterable[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    return {str(p.get("id")): p for p in products if isinstance(p, dict) and p.get("id")}


def targets_for_product(targets: Iterable[dict[str, Any]], product_id: str) -> list[dict[str, Any]]:
    return [t for t in targets if isinstance(t, dict) and str(t.get("product_id")) == str(product_id)]


def seller_match_key(name: str) -> str:
    s = str(name or "").strip().lower()
    s = re.sub(r"https?://", "", s)
    s = re.sub(r"\.(com\.ua|in\.ua|net\.ua|org\.ua|ua)$", "", s)
    s = re.sub(r"\b(store|shop)\b$", "", s)
    s = re.sub(r"[^a-zа-яіїєґ0-9]+", "", s, flags=re.IGNORECASE)
    return s


def parse_seller_aliases(raw: Any) -> dict[str, str]:
    out: dict[str, str] = {}
    if isinstance(raw, dict):
        for alias, canonical in raw.items():
            a = seller_match_key(str(alias))
            c = str(canonical or "").strip()
            if a and c: out[a] = c
    elif isinstance(raw, list):
        for row in raw:
            if isinstance(row, dict):
                a = seller_match_key(str(row.get("alias") or "")); c = str(row.get("canonical") or "").strip()
                if a and c: out[a] = c
    return out


def canonical_seller(name: str, aliases: dict[str, str]) -> str:
    return aliases.get(seller_match_key(name), str(name or "").strip())


def parse_hhmm(value: str, default: dtime) -> dtime:
    try:
        h, m = [int(x) for x in str(value).strip().split(":", 1)]
        return dtime(hour=max(0, min(h, 23)), minute=max(0, min(m, 59)))
    except Exception:
        return default


def in_quiet_hours(now: datetime, enabled: bool, start: str, end: str) -> bool:
    if not enabled:
        return False
    s = parse_hhmm(start, dtime(23, 0)); e = parse_hhmm(end, dtime(8, 0)); t = now.timetz().replace(tzinfo=None)
    if s == e:
        return False  # an empty period; "always silent" would hide every alert
    return (t >= s or t < e) if s > e else (s <= t < e)


def append_jsonl(path: Path, row: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(row, ensure_ascii=False) + "\n")


def read_jsonl(path: Path, limit: int = 500) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    try:
        with path.open("r", encoding="utf-8", errors="replace") as f:
            lines = deque(f, maxlen=max(1, limit))
    except OSError: return []
    for line in lines:
        try: obj = json.loads(line)
        except ValueError: continue
        if isinstance(obj, dict): rows.append(obj)
    return rows


def version_tuple(value: str) -> tuple[int, ...]:
    nums = re.findall(r"\d+", str(value or ""))
    return tuple(int(x) for x in nums[:4]) or (0,)


def is_newer_version(candidate: str, current: str) -> bool:
    a = version_tuple(candidate); b = version_tuple(current)
    n = max(len(a), len(b)); return a + (0,)*(n-len(a)) > b + (0,)*(n-len(b))


def _truthy(value: Any) -> bool:
    if isinstance(value, str): return bool(value.strip()) and value.strip().lower() not in {"0", "false", "no", "none", "—"}
    return bool(value)


_TEMPLATE_RE = re.compile(r"{{#(?P<open>if|unless|each)\s+(?P<arg>\w+)\s*}}|{{/(?P<close>if|unless|each)}}|{{\s*(?P<token>\w+)\s*}}", re.A)
_TEMPLATE_MAX_EACH_DEPTH = 3
_TEMPLATE_MAX_BLOCK_DEPTH = 40
_TEMPLATE_MAX_STEPS = 50_000
_TEMPLATE_MAX_CHARS = 200_000


def _parse_template(text: str) -> list[tuple]:
    """Template -> nested nodes. Tags without a partner stay in the text exactly as typed."""
    stack: list[tuple[str, str, str, list[tuple]]] = [("", "", "", [])]

    def give_up_block() -> None:
        _kind, _arg, raw, children = stack.pop()
        stack[-1][3].append(("text", raw))
        stack[-1][3].extend(children)

    pos = 0
    for m in _TEMPLATE_RE.finditer(text):
        if m.start() > pos: stack[-1][3].append(("text", text[pos:m.start()]))
        pos = m.end()
        if m["open"] and len(stack) <= _TEMPLATE_MAX_BLOCK_DEPTH:
            stack.append((m["open"], m["arg"], m.group(0), []))
        elif m["close"] and any(block[0] == m["close"] for block in stack):
            while stack[-1][0] != m["close"]: give_up_block()
            kind, arg, _raw, children = stack.pop()
            stack[-1][3].append((kind, arg, children))
        elif m["token"]:
            stack[-1][3].append(("token", m["token"]))
        else:
            stack[-1][3].append(("text", m.group(0)))
    if pos < len(text): stack[-1][3].append(("text", text[pos:]))
    while len(stack) > 1: give_up_block()
    return stack[0][3]


def render_template_advanced(template: str, values: dict[str, Any]) -> str:
    """Small safe template engine: {{token}}, {{#if x}}, {{#unless x}}, {{#each x}}; blocks may be nested.

    It intentionally has no eval/expressions. For backwards compatibility a scalar
    `top` may coexist with `_top_items`; {{#each top}} uses `_top_items` while
    plain {{top}} still renders the prebuilt block. Loops nested too deeply and
    oversized output are cut off, so no template can hang the app.
    """
    out: list[str] = []
    budget = {"steps": _TEMPLATE_MAX_STEPS, "chars": _TEMPLATE_MAX_CHARS}

    def emit(text: str) -> None:
        text = text[:budget["chars"]]
        budget["chars"] -= len(text)
        out.append(text)

    def render(nodes: list[tuple], scope: dict[str, Any], each_depth: int) -> None:
        for node in nodes:
            budget["steps"] -= 1
            if budget["steps"] < 0 or budget["chars"] <= 0: return
            kind = node[0]
            if kind == "text": emit(node[1])
            elif kind == "token":
                value = scope.get(node[1], "")
                emit("" if value is None or isinstance(value, (dict, list)) else str(value))
            elif kind == "each":
                items = scope.get(f"_{node[1]}_items", scope.get(node[1], []))
                if not isinstance(items, list) or each_depth >= _TEMPLATE_MAX_EACH_DEPTH: continue
                for idx, item in enumerate(items, 1):
                    render(node[2], {**scope, **(item if isinstance(item, dict) else {"this": item}), "index": idx}, each_depth + 1)
            elif _truthy(scope.get(node[1])) != (kind == "unless"):
                render(node[2], scope, each_depth)

    render(_parse_template(str(template or "")), dict(values), 0)
    return "".join(out)


def read_best_history(history_files: list[Path], target_ids: set[str], max_rows: int = 20000) -> list[dict[str, Any]]:
    points: deque[dict[str, Any]] = deque(maxlen=max_rows)
    for path in history_files:
        if not path.exists(): continue
        try:
            with path.open("r", encoding="utf-8-sig", newline="") as f:
                reader = csv.DictReader(f, delimiter=";")
                for row in reader:
                    if str(row.get("target_id") or "") not in target_ids: continue
                    try:
                        rank = int(row.get("rank") or 0); price = int(float(row.get("price_uah") or 0))
                    except Exception: continue
                    if rank != 1 or price <= 0: continue
                    points.append({"timestamp": row.get("timestamp", ""), "target_id": row.get("target_id", ""), "source": row.get("source", ""), "shop": row.get("shop", ""), "price": price})
        except Exception:
            continue
    return list(points)
