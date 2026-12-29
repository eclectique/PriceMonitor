"""Regression tests. Run from the repository: python -m unittest discover -s source/tests

The app keeps its data next to the source folder and imports older data from %LOCALAPPDATA%
on its first start, so the tests run on a copy of the source in a temporary folder with their
own LOCALAPPDATA. No browser, network, real settings or autostart entry is touched.
"""
import contextlib
import csv
import json
import os
import shutil
import sys
import tempfile
import threading
import time
import unittest
import urllib.error
import zipfile
from datetime import datetime
from pathlib import Path
from unittest import mock

SOURCE = Path(__file__).resolve().parent.parent
SANDBOX = Path(tempfile.mkdtemp(prefix="price-monitor-tests-"))
(SANDBOX / "program" / "source").mkdir(parents=True)
(SANDBOX / "localappdata").mkdir()
for item in SOURCE.iterdir():
    if item.is_file():
        shutil.copy2(item, SANDBOX / "program" / "source" / item.name)
os.environ["LOCALAPPDATA"] = str(SANDBOX / "localappdata")
sys.path.insert(0, str(SANDBOX / "program" / "source"))

import monitor as m  # noqa: E402
import pm_features as f  # noqa: E402

m.set_autostart = lambda *_: None
OFFER = m.Offer


def tearDownModule():
    shutil.rmtree(SANDBOX, ignore_errors=True)


def hotline(name):
    return f"https://hotline.ua/ua/test/{name}/"


def ekatalog(name):
    return f"https://ek.ua/ua/{name}.htm"


class AppTest(unittest.TestCase):
    """A MonitorApp with fake shops, fake Telegram and an empty data folder."""

    def setUp(self):
        self.assertTrue(str(m.APP_DIR).startswith(str(SANDBOX)), "tests must never use the real data folder")
        for path in m.APP_DIR.iterdir():
            shutil.rmtree(path) if path.is_dir() else path.unlink()
        m._HISTORY_BACKLOG.clear()
        self.prices, self.sent, self.toasts = {}, [], []
        patches = [
            mock.patch.object(m, "fetch_hotline_offers", lambda _s, url, _c=None: self.fetch(url, "hotline")),
            mock.patch.object(m, "fetch_ekatalog_offers", lambda _s, url, _c=None: self.fetch(url, "ekatalog")),
            mock.patch.object(m, "telegram_send", self.telegram),
            mock.patch.object(m.MonitorApp, "_wait_cancelable", lambda *_: None),
        ]
        for p in patches:
            p.start()
            self.addCleanup(p.stop)
        self.telegram_error = None
        self.app = m.MonitorApp()
        self.app.icon.notify = lambda message, title="": self.toasts.append(f"{title}\n{message}")
        self.app.settings.update(telegram_enabled=True, telegram_bot_token="1:x", telegram_chat_id="1", products=[], targets=[],
                                 language="en", source_retry_count=0, quiet_hours_enabled=False, telegram_notify_initial=True)

    def fetch(self, url, source):
        value = self.prices[url.split("?")[0]]
        if isinstance(value, Exception):
            raise value
        if callable(value):
            value = value()
        offers = value if isinstance(value, list) else [("Shop", value)]
        return [OFFER(shop, price, url, source) for shop, price in offers]

    def telegram(self, _token, _chat, message):
        if self.telegram_error:
            raise self.telegram_error
        self.sent.append(message)
        return 1

    def add(self, pid, *urls, **product):
        self.app.settings["products"].append(f.normalize_product({"id": pid, "name": f"Product-{pid}", **product}))
        for i, url in enumerate(urls):
            self.app.settings["targets"].append(m.normalize_target({"id": f"{pid}{i}", "product_id": pid, "name": pid, "url": url}))

    def check(self, *args):
        self.sent.clear()
        self.toasts.clear()
        return self.app.check_once(*args)

    def target_state(self, tid):
        return m.load_state()["targets"][tid]


class CheckTests(AppTest):
    def test_two_changed_products_show_one_windows_notification(self):
        for pid in "ab":
            self.prices[hotline(pid)] = 1000
            self.add(pid, hotline(pid))
        self.check()
        self.prices.update({hotline("a"): 800, hotline("b"): 900})
        self.check()
        self.assertEqual(len(self.toasts), 1)
        self.assertIn("Product-a: 800", self.toasts[0].replace("\xa0", " "))
        self.assertIn("Product-b: 900", self.toasts[0].replace("\xa0", " "))
        self.assertEqual(len(self.sent), 1)

    def test_changes_found_before_stop_are_reported(self):
        for pid in "ab":
            self.prices[hotline(pid)] = 1000
            self.add(pid, hotline(pid))
        self.check()
        self.prices.update({hotline("a"): 800, hotline("b"): m.CheckCancelled()})
        self.check()
        self.assertIn("Product-a", "".join(self.sent))
        self.assertTrue(self.app.status.startswith("Stopped"))

    def test_first_snapshot_is_sent_even_if_another_product_changed(self):
        self.prices[hotline("a")] = 1000
        self.add("a", hotline("a"))
        self.check()
        self.prices.update({hotline("a"): 900, hotline("new"): 500})
        self.add("new", hotline("new"))
        self.check()
        self.assertEqual(sorted("Product-new" in s for s in self.sent), [False, True])

    def test_same_error_is_reported_once(self):
        self.add("a", hotline("a"))
        reports = 0
        for i in range(3):
            self.prices[hotline("a")] = RuntimeError(f"no offers; debug=C:/x/debug-hotline-2026-{i}.html")
            self.check()
            reports += len(self.sent)
            self.assertNotIn("debug", "".join(self.sent + self.toasts))
        self.assertEqual(reports, 1)

    def test_history_locked_by_excel_costs_nothing(self):
        self.prices[hotline("a")] = 1000
        self.add("a", hotline("a"))
        real_open = Path.open

        def locked(path, *args, **kwargs):
            if path == m.HISTORY_FILE:
                raise PermissionError(13, "Permission denied")
            return real_open(path, *args, **kwargs)
        with mock.patch.object(Path, "open", locked):
            self.check()
        self.assertEqual(self.target_state("a0")["health"], "OK")
        self.prices[hotline("a")] = 1001
        self.check()
        rows = list(csv.DictReader(m.HISTORY_FILE.read_text(encoding="utf-8-sig").splitlines(), delimiter=";"))
        self.assertEqual([r["price_uah"] for r in rows], ["1000", "1001"])

    def test_target_price_alert_when_another_source_is_broken(self):
        self.prices.update({hotline("a"): 1000, ekatalog("a"): 1100})
        self.add("a", hotline("a"), ekatalog("a"), target_price=900)
        self.check()
        self.prices.update({hotline("a"): 850, ekatalog("a"): RuntimeError("down")})
        self.check()
        self.assertIn("Target price reached", "".join(self.sent))
        self.prices[ekatalog("a")] = 1100
        self.check()
        self.assertNotIn("Target price reached", "".join(self.sent), "the same event must not repeat")

    def test_failed_source_with_the_lowest_price_does_not_fake_a_drop(self):
        self.prices.update({hotline("a"): 1000, ekatalog("a"): 800})
        self.add("a", hotline("a"), ekatalog("a"), notify_drop_percent=5)
        self.check()
        self.prices[ekatalog("a")] = RuntimeError("down")
        self.check()
        self.prices[ekatalog("a")] = 800
        self.check()
        self.assertEqual(self.sent, [])

    def test_zero_turns_anomaly_protection_off(self):
        self.prices[hotline("a")] = 1000
        self.add("a", hotline("a"), anomaly_percent=0, verify_suspicious=False)
        self.check()
        self.prices[hotline("a")] = 300
        self.check()
        self.assertEqual(self.target_state("a0")["health"], "OK")
        self.assertEqual(self.target_state("a0")["offers"][0]["price"], 300)

    def test_anomaly_protection_still_works(self):
        self.prices[hotline("a")] = 1000
        self.add("a", hotline("a"), anomaly_percent=40, verify_suspicious=False)
        self.check()
        self.prices[hotline("a")] = 300
        self.check()
        self.assertEqual(self.target_state("a0")["health"], "Error")
        self.assertEqual(self.target_state("a0")["offers"][0]["price"], 1000)

    def test_top_change_waits_for_confirmation(self):
        self.prices[hotline("a")] = [("One", 1000), ("Two", 1100)]
        self.add("a", hotline("a"), confirm_top_checks=2, target_price=950)
        self.check()
        self.prices[hotline("a")] = [("New", 900), ("One", 1000), ("Two", 1100)]
        self.check()
        self.assertEqual(self.sent, [])
        self.check()
        self.assertIn("Target price reached", "".join(self.sent))

    def test_product_without_active_sources_is_skipped(self):
        self.add("a")
        self.assertEqual(self.app._active_products(self.app.settings), {})
        self.assertTrue(self.check())

    def test_check_does_not_start_during_backup(self):
        self.app.check_lock.acquire()
        try:
            self.assertFalse(self.app.check_once())
        finally:
            self.app.check_lock.release()


class SchedulerTests(AppTest):
    def setUp(self):
        super().setUp()
        self.prices[hotline("a")] = 1000
        self.add("a", hotline("a"))
        patcher = mock.patch.object(m, "browser_cycle", lambda: mock.MagicMock())
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_monitoring_survives_a_failed_save(self):
        self.app.product_due = {"a": time.monotonic()}
        with mock.patch.object(m, "save_state", side_effect=PermissionError("state.json in use")):
            self.app._worker_step()
        self.assertTrue(self.app.status.startswith("Error"))
        self.assertAlmostEqual(self.app.product_due["a"] - time.monotonic(), 60, delta=5)
        self.app.product_due["a"] = time.monotonic()
        self.app._worker_step()
        self.assertEqual(self.app._check_failures, 0)
        self.assertEqual(self.target_state("a0")["health"], "OK")

    def test_worker_thread_survives_unexpected_errors(self):
        with mock.patch.object(self.app, "_worker_step", side_effect=ValueError("boom")):
            thread = threading.Thread(target=self.app.worker, daemon=True)
            thread.start()
            thread.join(0.5)
            self.assertTrue(thread.is_alive())
            self.app.stop_event.set()
            self.app.wake_event.set()
            thread.join(5)
        self.assertFalse(thread.is_alive())

    def test_check_blocked_by_backup_is_retried_soon(self):
        self.app.product_due = {"a": time.monotonic()}
        self.app.check_lock.acquire()
        try:
            self.app._worker_step()
        finally:
            self.app.check_lock.release()
        self.assertLess(self.app.product_due["a"] - time.monotonic(), 20)

    def test_saving_settings_does_not_postpone_checks(self):
        soon = time.monotonic() + 30
        self.app.product_due = {"a": soon}
        self.app.request_reschedule()
        self.app._worker_step()
        self.assertEqual(self.app.product_due["a"], soon)

    def test_check_now_does_not_undo_stop(self):
        self.app.check_running = True
        self.app.request_stop_check()
        self.app.request_check()
        self.assertTrue(self.app.check_cancel_event.is_set())

    def test_stop_cancels_a_queued_check(self):
        self.app.request_check()
        self.app.request_stop_check()
        self.assertFalse(self.app.force_check)
        self.assertFalse(self.app.check_cancel_event.is_set())

    def test_ui_queue_survives_a_failing_handler(self):
        done = []
        self.app.ui_queue.put(("ui_call", lambda: 1 / 0))
        self.app.ui_queue.put(("ui_call", lambda: done.append(1)))
        self.app.process_ui_queue()
        self.assertEqual(done, [1])


class TelegramTests(AppTest):
    def test_alert_is_kept_while_offline_and_sent_later(self):
        self.telegram_error = urllib.error.URLError("no network")
        self.assertEqual(self.app.notify_telegram("price alert"), "queued")
        self.app.flush_quiet_queue()
        self.assertEqual(len(self.app._quiet_queue()), 1)
        self.telegram_error = None
        self.app.flush_quiet_queue()
        self.app.flush_quiet_queue()
        self.assertEqual(self.sent, ["price alert"])

    def test_queue_survives_a_restart(self):
        self.app._enqueue_notification("held", {})
        self.app._quiet_items = None
        self.app.flush_quiet_queue()
        self.assertEqual(self.sent, ["held"])

    def test_refused_message_does_not_block_the_queue_forever(self):
        self.app._enqueue_notification("bad", {})
        self.telegram_error = RuntimeError("can't parse entities")
        for _ in range(5):
            self.app.flush_quiet_queue()
        self.assertEqual(self.app._quiet_queue(), [])

    def test_result_says_what_happened(self):
        self.assertEqual(self.app.notify_telegram("x"), "sent")
        self.app.settings["telegram_bot_token"] = ""
        self.assertEqual(self.app.notify_telegram("x"), "skipped")
        self.app.settings["telegram_enabled"] = False
        self.assertEqual(self.app.notify_telegram("x"), "off")

    def test_quiet_hours(self):
        def at(hour, start, end):
            return f.in_quiet_hours(datetime(2026, 1, 1, hour).astimezone(), True, start, end)
        self.assertTrue(at(2, "23:00", "08:00"))
        self.assertFalse(at(12, "23:00", "08:00"))
        self.assertTrue(at(12, "10:00", "14:00"))
        self.assertFalse(at(12, "08:00", "08:00"))

    def test_malformed_token_is_not_put_into_the_error(self):
        with self.assertRaises(ValueError) as caught:
            m.telegram_api("secret token\n", "getMe")
        self.assertNotIn("secret", str(caught.exception))


class DataFileTests(AppTest):
    def test_damaged_settings_come_back_from_the_last_good_copy(self):
        settings = m.load_settings()
        settings["interval_minutes"] = 77
        m.save_settings(settings)
        m.SETTINGS_FILE.write_text('{"targets": [ {"broken', encoding="utf-8")
        self.assertEqual(m.load_settings()["interval_minutes"], 77)
        self.assertTrue(list(m.APP_DIR.glob("settings.corrupt-*.json")))

    def test_locked_state_stops_the_check_instead_of_erasing_the_baseline(self):
        m.save_state({"targets": {"x": {}}})
        with mock.patch.object(Path, "read_text", side_effect=PermissionError("locked")), mock.patch.object(m.time, "sleep"):
            self.assertRaises(m.DataFileError, self.app._begin_check_state)
        self.assertEqual(m.load_state()["targets"], {"x": {}})

    def test_save_waits_for_a_short_lock(self):
        real, calls = os.replace, []

        def busy(src, dst):
            calls.append(1)
            if len(calls) < 3:
                raise PermissionError("in use")
            return real(src, dst)
        with mock.patch.object(m.os, "replace", busy):
            m.save_state({"ok": 1})
        self.assertEqual(m.load_state(), {"ok": 1})
        self.assertEqual(list(m.APP_DIR.glob("*.tmp")), [])

    def test_backup_and_restore_round_trip(self):
        m.save_state({"marker": "before"})
        (m.APP_DIR / "debug-hotline-no-offers-1.html").write_text("page", encoding="utf-8")
        backup = SANDBOX / "backup.zip"
        m.create_data_backup(backup)
        with zipfile.ZipFile(backup) as zf:
            self.assertFalse([n for n in zf.namelist() if "debug-" in n])
        m.save_state({"marker": "after"})
        m.restore_data_backup(backup)
        self.assertEqual(m.load_state(), {"marker": "before"})
        self.assertEqual(list(m.APP_DIR.parent.glob("data.old-*")), [])

    def test_failed_restore_keeps_current_data(self):
        backup = SANDBOX / "backup2.zip"
        m.create_data_backup(backup)
        m.save_state({"marker": "current"})
        real, calls = shutil.copytree, []

        def fail_once(src, dst, **kwargs):
            calls.append(1)
            if len(calls) == 1:
                raise OSError("disk full")
            return real(src, dst, **kwargs)
        with mock.patch.object(m.shutil, "copytree", fail_once):
            self.assertRaises(OSError, m.restore_data_backup, backup)
        self.assertEqual(m.load_state(), {"marker": "current"})

    def test_debug_pages_do_not_pile_up(self):
        for i in range(9):
            (m.APP_DIR / f"debug-hotline-no-offers-2026010{i}.html").write_text("x", encoding="utf-8")
        m.prune_debug_artifacts("hotline-no-offers")
        self.assertEqual(len(list(m.APP_DIR.glob("debug-*.html"))), 5)

    def test_history_does_not_run_as_a_formula(self):
        m.write_history({"id": "t", "name": "N"}, [OFFER("=cmd|'/c calc'!A1", 1, "u", "hotline")])
        row = list(csv.reader(m.HISTORY_FILE.read_text(encoding="utf-8-sig").splitlines(), delimiter=";"))[-1]
        self.assertTrue(row[5].startswith("'="))
        self.assertEqual(m.csv_unsafe(row[5]), "=cmd|'/c calc'!A1")


class ProductTests(AppTest):
    def setUp(self):
        super().setUp()
        self.app.products_data, self.app.targets_data = [], []

    def import_csv(self, data):
        path = SANDBOX / "import.csv"
        path.write_bytes(data)
        return self.app.import_product_rows(self.app._read_products_csv(path))

    def test_prices_with_separators(self):
        cases = {"55000": 55000, "55 000": 55000, "55.000": 55000, "55,000": 55000, "1 234 567 грн.": 1234567, "55 000,50": 55000,
                 "55.000,50": 55000, "99.90": 99, "0,5": 0, "": 0, "abc": 0, "-5": 0, 55000.0: 55000, None: 0}
        for text, expected in cases.items():
            self.assertEqual(f.parse_price(text), expected, repr(text))
        self.assertIsNone(f.normalize_product({"target_price": ""})["target_price"])

    def test_links(self):
        self.assertEqual(m.detect_source("hotline.ua/ua/x/"), "hotline")
        self.assertEqual(m.detect_source("www.ek.ua/ua/x.htm"), "ekatalog")
        self.assertTrue(m.normalize_url("http://ek.ua/ua/x.htm").startswith("https://ek.ua/"))
        for bad in ("https://example.com/", "https://hotline.ua.example.com/x", "nothotline.ua/x", ""):
            self.assertRaises(ValueError, m.detect_source, bad)

    def test_error_language_follows_the_app(self):
        self.addCleanup(m.set_app_language, {"language": "en"})
        for language, text in (("en", "Only product links"), ("uk", "Підтримуються лише")):
            m.set_app_language({"language": language})
            self.assertRaisesRegex(ValueError, text, m.detect_source, "https://example.com/")

    def test_import_one_link_off_keeps_the_product_on(self):
        self.assertEqual(self.import_csv(f"On,Product,URL\nOn,X,{hotline('x')}\nOff,X,{ekatalog('x')}\n".encode()), (2, 0, 0))
        self.assertTrue(self.app.products_data[0]["enabled"])
        self.assertEqual([t["enabled"] for t in self.app.targets_data], [True, False])

    def test_import_keeps_the_id_of_an_existing_link(self):
        self.app.products_data.append(f.normalize_product({"id": "old", "name": "X"}))
        self.app.targets_data.append(m.normalize_target({"id": "history-id", "product_id": "old", "name": "X", "url": hotline("x")}))
        self.assertEqual(self.import_csv(f"On,Product,URL\nOn,X,{hotline('x')}\n".encode()), (0, 1, 0))
        self.assertEqual(self.app.targets_data[0]["id"], "history-id")

    def test_import_of_a_paused_product_keeps_its_links_on(self):
        self.import_csv(f"On,Product,URL\nOff,X,{hotline('x')}\n".encode())
        self.assertFalse(self.app.products_data[0]["enabled"])
        self.assertTrue(self.app.targets_data[0]["enabled"])

    def test_import_from_ukrainian_excel_and_multiline_names(self):
        self.import_csv(f'On;Product;URL\r\nOn;Зарядна станція;{hotline("x")}\r\n'.encode("cp1251"))
        self.assertEqual(self.app.products_data[0]["name"], "Зарядна станція")
        self.import_csv(f'On,Product,URL\nOn,"Two\nlines",{hotline("y")}\n'.encode())
        self.assertEqual(len(self.app.targets_data), 2)

    def test_product_without_links_keeps_its_settings(self):
        _targets, products = f.ensure_product_model([], [{"id": "a", "name": "A", "target_price": 5}])
        self.assertEqual(products[0]["target_price"], 5)

    def test_history_reader_keeps_the_newest_points(self):
        path = m.APP_DIR / "history.csv"
        rows = "".join(f"t{i};a;;hotline;1;Shop;{i + 1};u\n" for i in range(50))
        path.write_text("timestamp;target_id;target_name;source;rank;shop;price_uah;url\n" + rows, encoding="utf-8-sig")
        self.assertEqual([p["price"] for p in f.read_best_history([path], {"a"}, 3)], [48, 49, 50])


class TemplateTests(unittest.TestCase):
    def render(self, template, **values):
        return f.render_template_advanced(template, values)

    def test_nested_blocks(self):
        self.assertEqual(self.render("{{#if a}}A{{#if b}}B{{/if}}C{{/if}}", a=1, b=0), "AC")
        self.assertEqual(self.render("{{#unless a}}no{{/unless}}{{#if a}}yes{{/if}}", a=1), "yes")
        self.assertEqual(self.render("{{#each top}}{{index}}{{#if hot}}!{{/if}}{{shop}} {{/each}}", _top_items=[{"shop": "A", "hot": 1}, {"shop": "B"}]), "1!A 2B ")

    def test_values_are_not_templates(self):
        self.assertEqual(self.render("{{shop}}", shop="{{secret}}", secret="x"), "{{secret}}")

    def test_broken_tags_stay_visible(self):
        self.assertEqual(self.render("{{#if a}}x {{b}}", a=1, b=2), "{{#if a}}x 2")
        self.assertEqual(self.render("x{{/if}}"), "x{{/if}}")
        self.assertEqual(self.render("{{#each t}}{{#if a}}x{{/each}}", a=1, t=[1]), "{{#if a}}x")

    def test_deep_loops_cannot_hang_the_app(self):
        depth = 8
        started = time.monotonic()
        self.render("{{#each top}}" * depth + "{{shop}}" + "{{/each}}" * depth, _top_items=[{"shop": "A" * 50}] * 20)
        self.assertLess(time.monotonic() - started, 2)

    def test_default_templates_render(self):
        for templates in (m.DEFAULT_TELEGRAM_TEMPLATES, m.UK_DEFAULT_TELEGRAM_TEMPLATES):
            for kind, template in templates.items():
                self.assertNotIn("{{", m.render_template_preview(kind, template, templates), kind)


class UpdaterTests(unittest.TestCase):
    def test_only_github_over_https(self):
        for url in ("http://github.com/x", "https://github.com.evil.example/x", "file:///c:/x"):
            self.assertRaises(m.pm_update.UpdateError, m.pm_update._check_url, url)

    def test_download_without_checksum_is_refused(self):
        self.assertRaises(m.pm_update.UpdateError, m.pm_update.download_update, {"size": 5, "sha256": ""}, SANDBOX, "1")

    def test_newer_version(self):
        self.assertTrue(f.is_newer_version("3.10.0", "3.9.9"))
        self.assertFalse(f.is_newer_version("3.3", "3.3.0"))


class FakePage:
    """Just enough of a Playwright page for the site readers. Waiting moves a fake clock."""

    def __init__(self):
        self.clock, self.url, self.opened = 0.0, "", []

    def wait_for_timeout(self, ms):
        self.clock += ms / 1000

    def goto(self, url, **_):
        self.opened.append(url)
        self.url = self.redirects.get(url, url)
        return mock.Mock(status=200)

    def title(self):
        return "Product"

    def locator(self, _selector):
        return mock.Mock(inner_text=lambda **_: "Product. " + self.body)

    redirects, body = {}, ""


class HotlinePage(FakePage):
    def __init__(self, prices, declared=None, low=None, ready_after=0.0):
        super().__init__()
        self.rows = [{"shop": f"Shop{i}", "price": p, "url": "/go/price/1/"} for i, p in enumerate(prices)]
        self.meta = {"rows": self.rows, "offer_count": declared or len(prices), "min_price": low or min(prices, default=0), "max_price": 0}
        self.ready_after = ready_after

    def evaluate(self, script):
        if "readyState" in script:
            return ["complete", bool(self.rows) and self.clock >= self.ready_after]
        return self.meta


class HotlineReadyTests(unittest.TestCase):
    def read(self, page, top_n=5):
        with mock.patch.object(m.time, "monotonic", lambda: page.clock):
            return m._hotline_ready_offers(page, top_n, 60.0)

    def test_finished_list_is_read_without_waiting(self):
        page = HotlinePage([500, 510, 520, 530, 540, 550], declared=9)
        offers, _ = self.read(page)
        self.assertEqual([500, 510, 520], [o.price for o in offers[:3]])
        self.assertEqual(0.0, page.clock)

    def test_list_that_appears_later_is_waited_for(self):
        page = HotlinePage([500, 510], ready_after=0.4)
        self.assertEqual(2, len(self.read(page)[0]))
        self.assertGreaterEqual(page.clock, 0.4)

    def test_doubtful_lists_use_the_patient_path(self):
        for name, page in {
            "bot check": HotlinePage([]),
            "cheapest offer missing": HotlinePage([510, 520, 530, 540, 550], low=500),
            "few of many offers": HotlinePage([500, 510], declared=30),
        }.items():
            with self.subTest(name):
                self.assertIsNone(self.read(page))
                self.assertLess(page.clock, 3)


class EkatalogPage(FakePage):
    """Price list of three parts. order: how the site lists it once the price sort was clicked."""

    def __init__(self, parts, sortable=True, sorted_parts=None):
        super().__init__()
        self.parts, self.sorted_parts, self.sortable = parts, sorted_parts, sortable
        self.shown, self.old, self.more_clicks = 1, False, 0
        self.body = f"Усі ціни {sum(map(len, parts))}"

    def visible(self):
        return [r for part in self.parts[:self.shown] for r in part]

    def evaluate(self, script):
        if "setAttribute" in script:
            self.old = True
        elif "order_=price" in script:
            if not self.sortable:
                return "missing"
            self.parts, self.old = self.sorted_parts or self.parts, False
            return "clicked"
        elif "p_start_=" in script:
            if self.shown >= len(self.parts):
                return False
            self.shown, self.more_clicks = self.shown + 1, self.more_clicks + 1
            return True
        elif "data-pm-old" in script:
            return [len(self.visible()), len(self.visible()) if self.old else 0]
        elif "shopClass" in script:
            return [{"shopClass": f"shop-{s}", "shop": s, "title": s, "priceText": f"{p} грн.", "url": f"https://ek.ua/go/{s}/"} for s, p in self.visible()]
        else:
            return len(self.visible())


class EkatalogReaderTests(unittest.TestCase):
    PARTS = [[("A", 900), ("B", 950)], [("C", 700), ("D", 990)], [("E", 500), ("F", 800)]]
    SORTED = [[("E", 500), ("C", 700)], [("F", 800), ("A", 900)], [("B", 950), ("D", 990)]]

    def read(self, page, url="https://ek.ua/ua/prices/thing/", top_n=2):
        context = mock.Mock(new_page=lambda: page)
        with mock.patch.object(m, "_playwright_session", contextlib.nullcontext), \
                mock.patch.object(m, "launch_headless_context", lambda *_: (mock.Mock(), context)), \
                mock.patch.object(m, "_save_browser_state", lambda *_: None), \
                mock.patch.object(m.time, "monotonic", lambda: page.clock):
            return [(o.shop, o.price) for o in m.fetch_ekatalog_offers({"top_n": top_n}, url)]

    def test_sorted_list_stops_once_it_has_enough_shops(self):
        page = EkatalogPage(self.PARTS, sorted_parts=self.SORTED)
        self.assertEqual([("E", 500), ("C", 700)], self.read(page))
        self.assertEqual(0, page.more_clicks)
        page = EkatalogPage(self.PARTS, sorted_parts=self.SORTED)
        self.assertEqual([("E", 500), ("C", 700), ("F", 800)], self.read(page, top_n=3))
        self.assertEqual(1, page.more_clicks)

    def test_unsorted_list_is_read_to_the_end(self):
        for name, page in {
            "no sort control": EkatalogPage(self.PARTS, sortable=False),
            "site ignores the order": EkatalogPage(self.PARTS),
        }.items():
            with self.subTest(name):
                page.parts = [[("B", 950), ("A", 900)], *self.PARTS[1:]]
                self.assertEqual([("E", 500), ("C", 700)], self.read(page))
                self.assertEqual(2, page.more_clicks)

    def test_product_link_reads_its_sortable_price_list(self):
        page = EkatalogPage(self.PARTS, sorted_parts=self.SORTED)
        self.read(page, "https://ek.ua/ua/SOME-THING-256GB.htm")
        self.assertEqual(["https://ek.ua/ua/prices/some-thing-256gb/"], page.opened)

    def test_price_list_that_leads_elsewhere_is_not_used(self):
        page = EkatalogPage(self.PARTS, sortable=False)
        page.redirects = {"https://ek.ua/ua/prices/thing/": "https://ek.ua/ua/list/122/"}
        self.read(page, "https://ek.ua/ua/THING.htm")
        self.assertEqual("https://ek.ua/ua/THING.htm", page.opened[-1])

    def test_price_list_address(self):
        self.assertEqual("https://ek.ua/prices/x-1/", m._ekatalog_price_list_url("https://ek.ua/X-1.htm"))
        for url in ("https://ek.ua/ua/prices/x-1/", "https://ek.ua/ua/list/122/", "https://ek.ua/ua/X.htm?a=1", "https://ek.ua/ua/m/X.htm", ""):
            self.assertEqual("", m._ekatalog_price_list_url(url), url)


class WindowTests(AppTest):
    def open_window(self, visible=False):
        """Build the window without showing it. visible: let it refresh as if it were on screen."""
        self.app.show_on_start = False
        self.app.products_data = [dict(p) for p in self.app.settings["products"]]
        self.app.targets_data = [dict(t) for t in self.app.settings["targets"]]
        try:
            self.app.build_gui()
        except m.tk.TclError as e:
            self.skipTest(f"no display: {e}")
        root, ui, errors = self.app.root, self.app.ui, []

        def close():
            for job in root.tk.splitlist(root.tk.call("after", "info")):
                root.tk.call("after", "cancel", job)
            root.update_idletasks()
            root.destroy()
        self.addCleanup(close)
        root.report_callback_exception = lambda *a: errors.append(a[1])
        if visible:
            self.app._window_visible = lambda: True
            self.app.refresh_targets_tree()
        return root, ui, errors

    def test_one_product_is_always_selected(self):
        for pid in "abc":
            self.add(pid, hotline(pid))
        _root, ui, _errors = self.open_window(visible=True)
        app, tree = self.app, self.app.targets_tree
        app.ask_yes_no = lambda *_a, **_k: True
        selected = lambda: (app._selected_product() or {}).get("id")  # noqa: E731
        self.assertEqual("a", selected())
        tree.selection_set("b")
        self.assertEqual("b", selected())
        self.assertEqual("Product-b", ui.d_title.cget("text"))

        # A search that hides the selected product leaves it open on the right.
        app.product_search_var.set("product-c")
        app.refresh_targets_tree()
        self.assertEqual(("c",), tree.get_children())
        self.assertEqual("b", selected())
        app.product_search_var.set("")
        app.refresh_targets_tree()

        app.ui_remove_target()
        self.assertEqual("c", selected())  # the next one takes its place
        app.ui_remove_target()
        self.assertEqual("a", selected())
        self.assertEqual("", ui.d_empty.winfo_manager())
        app.ui_remove_target()
        self.assertIsNone(selected())
        self.assertEqual("place", ui.d_empty.winfo_manager())

    def test_filter_of_a_folder_that_is_gone_is_dropped(self):
        self.add("a", hotline("a"), folder="Audio")
        self.add("b", hotline("b"))
        _root, ui, _errors = self.open_window(visible=True)
        self.app.product_folder_var.set("Audio")
        self.assertEqual(("a",), self.app.targets_tree.get_children())
        self.assertEqual("Audio", ui.filter_text.cget("text"))
        self.app.products_data[0]["folder"] = ""
        self.app.refresh_targets_tree()
        self.assertEqual(("a", "b"), self.app.targets_tree.get_children())
        self.assertEqual("", ui.filter_bar.winfo_manager())

    def test_new_link_asks_only_when_it_may_be_the_missing_second_site(self):
        self.add("a", hotline("a"))
        self.open_window(visible=True)
        app, asked = self.app, []
        app.ask_yes_no = lambda text, **_k: asked.append(text) or True
        app.show_message = lambda text, **_k: self.fail(text)
        app.new_target_url_var.set(hotline("second-thing"))
        app.ui_add_target()
        self.assertEqual([], asked)
        self.assertEqual(2, len(app.products_data))
        self.assertNotEqual("a", app._selected_product()["id"])  # the new one is open
        app.targets_tree.selection_set("a")
        app.new_target_url_var.set(ekatalog("OTHER-NAME"))
        app.ui_add_target()
        self.assertEqual(1, len(asked))
        self.assertEqual(["hotline", "ekatalog"], [t["source"] for t in app._product_targets("a")])

    def test_list_and_details_show_the_state_of_a_product(self):
        self.prices[hotline("a")] = [(f"Shop{i}", 1000 + i * 10) for i in range(9)]
        self.prices[hotline("b")] = RuntimeError("no offers were found")
        self.prices[hotline("c")] = 500
        self.add("a", hotline("a"), target_price=900)
        self.add("b", hotline("b"))
        self.add("c", hotline("c"), notify=False)
        self.app.settings["top_n"] = 9
        self.check()
        self.app.settings["products"][2]["enabled"] = False
        root, ui, errors = self.open_window(visible=True)
        rows = {r["id"]: r for r in self.app.targets_tree.rows}
        self.assertEqual(("1 000 грн", "Shop0, " + m.source_label("hotline")), (rows["a"]["price"], rows["a"]["sub"]))
        self.assertTrue(rows["b"]["sub"].startswith("Problem: Hotline"), rows["b"]["sub"])
        self.assertEqual("Paused · alerts off", rows["c"]["sub"])

        self.assertEqual(("1 000 грн", "900 грн", "100 грн to go"), tuple(ui.d_vars[k].get() for k in ("best", "target", "target_sub")))
        self.assertEqual(6, len(ui.d_offers.rows))
        self.assertEqual("Show all 9 offers", ui.d_all_offers.cget("text"))
        ui._toggle_offers()
        self.assertEqual(9, len(ui.d_offers.rows))
        self.assertEqual("+80", ui.d_offers.rows[-1]["cells"][3][0])
        self.assertEqual("", ui.d_paused.winfo_manager())

        ui.show_details("b")
        self.assertIn("no offers", ui.d_sources.rows[0]["note"][0])
        ui.show_details("c")
        self.assertEqual("grid", ui.d_paused.winfo_manager())
        self.assertEqual("Alerts are off", ui.d_rules.rows[0]["cells"][0][0])
        self.app.ui_toggle_target()
        self.assertEqual("", ui.d_paused.winfo_manager())
        root.update_idletasks()
        self.assertEqual([], errors)

    def test_names_in_the_chart_never_cover_a_line(self):
        root, ui, _errors = self.open_window()
        plot = (60, 24, 760, 300)
        straight = lambda y: [(x, y) for x in range(60, 761, 10)]  # noqa: E731
        wave = [(x, 160 + 40 * m.pm_ui.math.sin(x / 60)) for x in range(60, 761, 5)]
        for name, curves, beside in (
            ("apart", {"hotline": straight(200), "ekatalog": straight(120)}, True),
            ("wave", {"hotline": wave, "ekatalog": [(x, y - 45) for x, y in wave]}, True),
            ("on top of each other", {"hotline": straight(200), "ekatalog": straight(200)}, True),
            ("three points at the edge", {"hotline": [(700, 100), (730, 110), (760, 90)]}, False),
        ):
            with self.subTest(name):
                canvas = m.tk.Canvas(root)
                ui._label_lines(canvas, curves, plot, None)
                boxes = [canvas.bbox(i) for i in canvas.find_withtag("name") if canvas.type(i) == "text"]
                self.assertEqual(len(curves), len(boxes))
                self.assertEqual(beside, all(b[1] > 20 for b in boxes))
                for x0, y0, x1, y1 in boxes if beside else ():
                    for curve in curves.values():
                        self.assertFalse([1 for x, y in curve if x0 <= x <= x1 and y0 + 2 <= y <= y1 - 2])

    def test_arrow_keys_keep_the_whole_selected_row_in_view(self):
        for i in range(40):
            self.add(f"p{i:02}", hotline(f"p{i:02}"))
        _root, ui, errors = self.open_window(visible=True)
        rows = ui.product_list
        rows.unbind("<<TreeviewSelect>>")  # the list alone: the right side need not follow 165 key presses
        row, canvas = m.pm_ui.px(rows.ROW), rows.canvas
        canvas.winfo_width = lambda: 400
        for height in (500, 808, 811):
            canvas.winfo_height = lambda height=height: height
            rows._draw()
            for step in [1] * 30 + [-1] * 25:
                rows._move(step)
                top = rows.index(rows.selection()[0]) * row - canvas.canvasy(0)
                self.assertTrue(0 <= top <= height - row, (height, rows.selection(), top))
        self.assertEqual([], errors)

    def test_long_names_are_shortened_to_the_free_space(self):
        root, _ui, _errors = self.open_window()
        font = m.pm_ui.font_of(root, 11, "bold")
        self.assertEqual("Short", m.pm_ui.fit_text(font, "Short", 400))
        cut = m.pm_ui.fit_text(font, "A very long product name " * 5, 200)
        self.assertTrue(cut.endswith("…") and font.measure(cut) <= 200)

    def test_chart_steps_are_whole_prices(self):
        for lo, hi in ((447, 456), (44900, 47700), (10, 14), (99_000, 143_000)):
            ticks = m.pm_ui.nice_ticks(lo, hi, 5)
            self.assertTrue(all(float(v).is_integer() for v in ticks), ticks)
            self.assertTrue(ticks[0] <= lo and ticks[-1] >= hi and len(ticks) <= 8, ticks)

    def test_pages_are_built_later_without_losing_anything(self):
        self.add("a", hotline("a"))
        self.app.settings.update(interval_minutes=42, telegram_bot_token="1:keep", quiet_hours_start="21:15")
        root, ui, errors = self.open_window()
        self.assertEqual({"products"}, set(ui.pages))

        # Saving works before the Settings page was ever opened.
        saved = self.app.ui_collect_settings()
        self.assertEqual((42.0, "1:keep", "21:15"), (float(saved["interval_minutes"]), saved["telegram_bot_token"], saved["quiet_hours_start"]))

        # The log keeps refreshing although its page does not exist yet.
        with mock.patch.object(root, "after") as after:
            self.app.refresh_log_view()
        after.assert_called_once()

        # A page opened while it is being prepared is not built twice, and preparing changes nothing on screen.
        steps = ui._prepare_pages()
        next(steps)
        ui.show_page("settings")
        self.assertEqual({"products", "settings"}, set(ui.pages))
        ui.show_page("products")
        for _ in steps:
            pass
        self.assertEqual({"products", "activity", "settings"}, set(ui.pages))
        self.assertEqual(3, len(ui._holder.winfo_children()))
        self.assertEqual("products", ui.page)
        self.assertIs(ui.pages["products"], root.nametowidget(root.tk.splitlist(root.tk.call("winfo", "children", ui._holder))[-1]))
        for name in ("settings", "activity", "products"):
            ui.show_page(name)
            root.update_idletasks()
        self.assertEqual(saved, self.app.ui_collect_settings())
        self.assertEqual([], errors)


class SettingsFileTests(unittest.TestCase):
    def test_shipped_settings_hold_no_secrets(self):
        settings = json.loads((SOURCE / "default_settings.json").read_text(encoding="utf-8"))
        for key in ("telegram_bot_token", "telegram_chat_id", "telegram_template_test_bot_token", "telegram_template_test_chat_id"):
            self.assertFalse(settings.get(key), key)


if __name__ == "__main__":
    unittest.main()
