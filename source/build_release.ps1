# Builds "Price Monitor Portable vX.Y.Z.exe" from this folder.
# Uses a short-path venv because Playwright's driver files exceed MAX_PATH under long folders.
#   powershell -ExecutionPolicy Bypass -File build_release.ps1
$ErrorActionPreference = 'Stop'
$Source = $PSScriptRoot
$Root = Split-Path $Source -Parent
$Venv = Join-Path $Root '.buildenv'
$Work = Join-Path $Root '.build'

if (-not (Test-Path "$Venv\Scripts\python.exe")) {
    uv venv --python 3.12 $Venv
    uv pip install --python "$Venv\Scripts\python.exe" pyinstaller "playwright==1.63.0" pystray pillow
}
& "$Venv\Scripts\python.exe" -m unittest discover -s (Join-Path $Source 'tests')
if ($LASTEXITCODE -ne 0) { throw 'Tests failed: nothing was built' }

if (Test-Path $Work) { Remove-Item $Work -Recurse -Force }
New-Item -ItemType Directory $Work | Out-Null
'monitor.py','pm_features.py','pm_ui.py','pm_update.py','PriceMonitor.spec','default_settings.json','price_monitor.ico','products_example.csv','PORTABLE_README_UA.txt' |
    ForEach-Object { Copy-Item (Join-Path $Source $_) $Work }

Push-Location $Work
try {
    # PriceMonitor.spec lists what is left out to stay under 50 MB (see the comments in it).
    & "$Venv\Scripts\python.exe" -m PyInstaller --noconfirm --clean PriceMonitor.spec
    if ($LASTEXITCODE -ne 0) { throw 'PyInstaller failed' }
} finally { Pop-Location }

$Version = (Select-String -Path (Join-Path $Source 'monitor.py') -Pattern '^APP_VERSION = "([^"]+)"').Matches[0].Groups[1].Value
$Out = Join-Path $Root "Price_Monitor_Portable_v$Version"
New-Item -ItemType Directory -Force $Out | Out-Null
Copy-Item "$Work\dist\PriceMonitor.exe" "$Out\PriceMonitor.exe" -Force

# Packaging check: no GUI, network or autostart changes.
$Test = Join-Path $Work 'selftest'
New-Item -ItemType Directory $Test | Out-Null
Copy-Item "$Work\dist\PriceMonitor.exe" $Test
$p = Start-Process "$Test\PriceMonitor.exe" -ArgumentList '--self-test' -Wait -PassThru
if ($p.ExitCode -ne 0) { throw "Self-test failed: $(Get-Content "$Test\app\data\self-test.json" -Raw)" }
$size = (Get-Item "$Out\PriceMonitor.exe").Length
if ($size -gt 50MB) { Write-Warning "EXE is $size bytes: over Telegram's 50 MB bot upload limit" }
"Built $Out\PriceMonitor.exe (v$Version), self-test OK"
"SHA256: $((Get-FileHash "$Out\PriceMonitor.exe" -Algorithm SHA256).Hash)"
