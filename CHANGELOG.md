# Changelog

## 3.4.0 — 2026-12-29

New look: your products and the details of the selected one are now side by side in one window.

**Products**

- The list is on the left; the selected product is on the right with its price, target, lowest price, chart, offers, alerts and sources. There is no separate details page to open and close any more.
- The chart shows your target price as a dashed line and names each site next to its line. Hotline is always green and E-Katalog amber, also in the price history window.
- Folders and filters moved into the filter button inside the search field. Import, export and quit are in the "⋯" menu next to "Products".
- Pasting a link asks whether it belongs to the selected product only when that product has no link to that site yet. Otherwise it is added as a new product straight away.
- Up, Down, Home and End move through the list. A right click or the "⋯" button shows everything you can do with a product.

**Window**

- The menu is a narrow strip of icons; point at one to see its name. The dot above the settings icon shows whether monitoring is running.
- New green colours for all pages and dialogs. Price rises are still green and price drops red.
- Fixed: the "Maximize / Restore" button in the Telegram template editor and two table columns were cut off.

Price checks, alerts, Telegram messages and your data are unchanged from 3.3.7.

## 3.3.7 — 2026-12-29

Speed release: price checks take less than half the time, and the window opens about twice as fast.

**Price checks**

- Prices are read as soon as they are on the page instead of after fixed pauses: one product on both sites took 4.7 s instead of 11.4 s on the test PC. Pages that look unusual (a bot check, an incomplete list) are still given time to finish loading.
- E-Katalog: when the list is sorted by price and already has enough shops, the rest of the list is no longer loaded.
- Fixed: for E-Katalog links ending in `.htm`, cheap shops could be missed on products with many offers, because that page is not sorted by price. The app now reads the product's sorted price list, so such products may show a one-time price change.

**Window**

- The Products page appears first; the other pages are prepared in the background while you are not using the app.

## 3.3.6 — 2026-12-29

Reliability release: monitoring no longer stops silently, and alerts no longer get lost.

**Monitoring**

- One failed write of a data file (antivirus, backup tool, full disk) used to stop monitoring for good while the window still said "Monitoring is on". Checks now continue, retry on their own, and the status card says when the last check failed.
- Saving settings no longer postpones the next check, and a check that falls during a backup or restore runs right after it.
- **Stop** followed by **Check now** no longer cancels the stop.

**Alerts**

- When two or more products changed in one check, no Windows notification appeared. Now there is one with all of them.
- Changes found before you press **Stop** are still reported; before, they were lost.
- The first snapshot of a new product is sent even if another product changed in the same check.
- If Telegram is unreachable, the alert is kept and sent with a later check. Alerts held for quiet hours leave the queue only after they were delivered.
- Target-price, drop and new-low alerts work even while one of the product's sites is failing.
- The same site error is reported once, not on every check.
- "Send again" tells you if the message was not sent.
- Quiet hours with the same start and end no longer mean "always silent"; wrong times are refused when you save.

**Prices and products**

- "55.000" and "55,000" in the target price mean 55 000, not 55.
- "0 = Off" for anomaly protection really turns it off.
- Prices of a source you turned off no longer count as the current lowest price.
- An open history CSV in Excel no longer makes a check fail; the rows are added later.
- Links without `https://` are accepted, and a link cannot be added twice by editing another one.
- CSV import keeps the price history of existing links, handles On/Off per link, files saved by Ukrainian Excel and names with line breaks.
- A product keeps its settings after its last link is removed.

**Data safety**

- Settings are written safely and have a last-good copy. A damaged settings file is kept aside and restored from that copy instead of being replaced by defaults.
- A failed restore puts your current data back.
- Text from web pages can no longer run as a formula when you open the CSV in Excel.
- Saved debug pages are limited to the newest five per kind and are not included in backups.
- Files you deleted from the data folder no longer come back at the next start.

**Other**

- Templates: nested `{{#if}}` blocks work, and a deeply nested loop can no longer freeze the app.
- Mixed English and Ukrainian texts are fixed in both languages; release dates show local time.
- Closing the update window during a download cancels the update.
- The source code and its tests are now in this repository.

## 3.3.5 — 2026-10-27

- Errors are orange in Alerts & activity, product rows, source details and the error banner. Price drops remain red and price rises remain green.

## 3.3.4 — 2026-10-20

Sharp text on scaled displays, clearer price colours.

- Sharp text and icons at 125%, 150% and other Windows display scaling: the app now draws at the screen's real resolution instead of being stretched (blurry, pixelated) by Windows. The layout scales with the display.
- Price rise is green, price drop is red (Alerts & activity, "Change in 24 hours").
- "Change in 24 hours" shows the percentage on the line below, so the amount is no longer cut off.
- Jagged fallback symbols (✓ ⚠ ⏸ ✕) replaced with smooth drawn ones; smooth check boxes in dialogs; clipped buttons and links fixed.

## 3.3.3 — 2026-10-20

Smoother chart, tray start option, clearer update notice.

- Smoother, cleaner price chart: smooth anti-aliased curves through every daily price (no overshoot), a soft colour fade under each line, round axis values and lighter grid lines. Hover to see the date and each site's price.
- New option Settings → Checking schedule → **Start hidden in the tray** (on by default). Turn it off to open the window at every start.
- When a new version is found, the **What's new** window opens by itself once for that version (also from the tray; not for skipped versions or with automatic install). The tray icon shows an orange dot, its tooltip names the version and the tray menu shows **Update available**.

## 3.3.2 — 2026-10-20

Fix: restart after an update.

- After installing an update, the app could fail to restart with "Failed to load Python DLL … _MEI…\python312.dll". The update itself was installed; only the automatic restart failed. The new version now starts as a fresh, independent program after updating.
- Updating from 3.2.0–3.3.1 can still show this message once (the restart is done by the old version) — click OK and start Price Monitor again; it is already updated.

## 3.3.1 — 2026-10-20

Smaller download, same app.

- The EXE no longer bundles parts the app never uses (unused image codecs and font engine, browser developer tools, a time-zone database). It is about 8 MB smaller and unpacks a little faster at every start.
- No change in behaviour: price checks, the window, tray icon and updates work exactly as in 3.3.0.

## 3.3.0 — 2026-10-20

Lighter on weak PCs, smoother switches.

- Faster, lighter price checks: one browser is shared by all sources of a check, and pages load without images, fonts, ads and third-party trackers ("Don't load images", on by default). Measured on 2 products × 2 sites: check time 29.9 s → 18.6 s, browser CPU −58%, peak browser memory 885 MB → 502 MB — same prices found. If a site fails in light mode, the retry loads the page fully.
- Almost no CPU while in the tray: the hidden window no longer re-reads the log or redraws (idle CPU −96%).
- The log file rotates at 2 MB; price and alert history are read incrementally; product search waits until you stop typing.
- Smaller, smoother on/off switches with hover and focus states.

## 3.2.0 — 2026-10-20

Built-in updates.

- The app checks for new versions on its own, **every day** or **every week** (Settings → App updates; can be turned off). The check is one request to GitHub and never interrupts a price check.
- When a new version is out, a banner appears with **What's new & update**: read the release notes, then **Update now**, **Skip this version** or close.
- **Update now** downloads the new EXE from GitHub, verifies its size and SHA-256 checksum, backs up your data, replaces the program file in place (autostart keeps working) and restarts. Products, price history and settings are kept.
- Optional **Install updates automatically** does the same unattended, waiting until no price check is running.
- Updates come only from github.com/eclectique/price-monitor over HTTPS; files without a matching checksum are refused.
- The previous manifest/ZIP update mechanism has been removed.

## 3.1.0 — 2026-10-20

New main window. Monitoring, Telegram and settings behaviour is unchanged.

- Sidebar navigation (Products · Alerts & activity · Settings) with a live status card: monitoring state, countdown to the next check, last success.
- Products: summary tiles, a clear "Track a new product" box, filters (All / Changed in 24h / Needs attention), search and folders. Each product shows the lowest price, where it is, the 24-hour change, a plain-language status and the last check time.
- Product details (double-click a product): lowest price and shop, 24-hour change, lowest-ever price, target price, a Hotline vs E-Katalog price chart, every current offer across both sites, source health, and the alert rules in plain words.
- Alerts & activity: every Telegram alert in plain language with copy / send again, plus the technical log and "Copy diagnostics".
- Settings: grouped cards with switches. A banner reminds you to save unsaved changes.
- New light theme for all windows and dialogs. The window is freely resizable; F11 toggles fullscreen.
