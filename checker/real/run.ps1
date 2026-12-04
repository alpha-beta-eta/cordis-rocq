# 在原生 Windows 的 dsh 宿主上跑一个场景 (run.sh 的 Windows 版, 在 PowerShell 中运行).
# 用法: powershell -File run.ps1 <名字> <场景.json> <插件>...
#   插件写成 npm 规格 (如 dsh-ops@0.5.5) 或 link:<绝对路径>, 按给定次序装进一个全新的 web profile; 驱动插件最后装.
#   宿主的 DSH_HOME、HOME、USERPROFILE 都在 %TEMP%\cordis-real-<名字> 下, 不碰你自己的 dsh.
# 需要: %LOCALAPPDATA%\cordis-check 下的 Node 24、npm 装好的 @deepseek-ai/dsh 与 corepack 的 pnpm (见 README).
# 与 run.sh 不同: Windows 上没有 unshare -n, 宿主运行时网络不隔离.
param([Parameter(Mandatory)][string]$Name, [Parameter(Mandatory)][string]$Scenario, [Parameter(ValueFromRemainingArguments)][string[]]$Plugins)
$ErrorActionPreference = 'Stop'
$Here = $PSScriptRoot
$Scenario = (Resolve-Path $Scenario).Path
$T = "$env:LOCALAPPDATA\cordis-check"
$N = "$T\node-v24.22.3-win-x64"
$env:Path = "$T\bin;$N;$env:Path"
$Root = Join-Path $env:TEMP "cordis-real-$Name"
if (Test-Path $Root) { Remove-Item -Recurse -Force $Root }
New-Item -ItemType Directory -Force "$Root\home", "$Root\dsh" | Out-Null
$env:DSH_HOME = "$Root\dsh"; $env:HOME = "$Root\home"; $env:USERPROFILE = "$Root\home"
$env:pnpm_config_store_dir = "$T\pnpm-store"   # pnpm 的包存储跨运行共用
$env:COREPACK_ENABLE_DOWNLOAD_PROMPT = '0'
Set-Location "$T\dsh-host"
function Invoke-Dsh { $ErrorActionPreference = 'Continue'; & "$N\npx.cmd" dsh @args 2>&1 | ForEach-Object { "$_" } | Out-File -Append -Encoding utf8 "$Root\add.log"; if ($LASTEXITCODE) { Get-Content "$Root\add.log"; throw "dsh $args failed" } }
Invoke-Dsh web --help                                   # 生成 profile
foreach ($p in $Plugins) { Invoke-Dsh plugin --profile web add --ignore-scripts $p }
Copy-Item -Recurse "$Here\driver" "$Root\driver"
Invoke-Dsh plugin --profile web add --ignore-scripts "link:$Root\driver"
$env:CHECK_REAL_SCENARIO = $Scenario; $env:CHECK_REAL_OUT = "$Root\out.json"
"== host network: NOT isolated (Windows)"
$host_ = Start-Process -FilePath "$N\npx.cmd" -ArgumentList 'dsh', 'web', '--no-open', '--port', '0' -NoNewWindow -PassThru `
  -RedirectStandardOutput "$Root\host.log" -RedirectStandardError "$Root\host.err.log"
for ($i = 0; $i -lt 300; $i++) {
  Start-Sleep -Seconds 1
  if ((Test-Path "$Root\out.json") -and (Select-String -Quiet -Path "$Root\out.json" -Pattern '"op": "done"')) { break }
  if ($host_.HasExited) { "host exited early"; break }
}
& taskkill.exe /T /F /PID $host_.Id 2>&1 | Out-Null
$bundles = & "$N\node.exe" -e "console.log(require(process.argv[1]).dsh.profile.bundles.join(' > '))" "$Root\dsh\profiles\web\package.json"
"== bundles: $bundles"
"== driver log ($Root\out.json)"
if (Test-Path "$Root\out.json") { & "$N\node.exe" "$Here\show.mjs" "$Root\out.json" } else { "(none)" }
"== host log tail ($Root\host.log)"
Get-Content -Tail 25 "$Root\host.log", "$Root\host.err.log" -ErrorAction SilentlyContinue
