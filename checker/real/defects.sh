#!/bin/sh
# 在真实宿主 dsh 0.2.2-rc.5 上复现论文附录 A 的 22 个缺陷并自动判定 (在 WSL 中, 本目录下, 先跑过 setup.sh).
# 用法: sh defects.sh [run|check]   run (默认) 跑全部场景再判定; check 只对已有的输出判定
# 每个场景一个一次性的宿主, 输出在 /tmp/cordis-real-defect-<名字>/, 日志在 /tmp/cordis-real-logs/. JOBS=同时跑几个 (默认 6).
HERE=$(cd "$(dirname "$0")" && pwd); cd "$HERE"
JOBS=${JOBS:-6}
if [ "${1:-run}" = run ]; then
  xargs -P "$JOBS" -L 1 sh -c 'n=$0; s=$1; shift; mkdir -p /tmp/cordis-real-logs
    sh run.sh defect-$n scenarios/$s.json "$@" > /tmp/cordis-real-logs/$n.log 2>&1; echo "ran $n (exit $?)"' <<E
base process-baseline
windows-mcp windows-mcp dsh-windows-mcp@0.2.11
whale whale dsh-whale-widget@0.4.2
dshmarket dshmarket dshmarket@1.80.0
dsh-remote dsh-remote dsh-remote@1.3.1
workbuddy connect-workbuddy dsh-connect-workbuddy@5.31.0
qqbot qqbot @tencent-connect/dsh-qqbot@0.5.5
free-search free-search-reuse dsh-free-search@0.9.82
ops ops-section dsh-ops@0.5.5
mobile mobile-unload dsh-mobile-plugin@0.5.97
im process-im @xmanrui/dsh-im@5.10.0
late-skills remote-late-skills dsh-remote@1.3.1
harness-web remote-harness-webserver ds-harness-remote@0.6.7
token-diet token-diet-late-webserver dsh-token-diet@0.1.0
restarts restart-providers dshmarket@1.80.0 dsh-image-gen@0.11.4 dsh-free-search@0.9.82
pair-ab remote-pair ds-harness-remote@0.6.7 dsh-remote@1.3.1
pair-ba remote-pair dsh-remote@1.3.1 ds-harness-remote@0.6.7
process process-state dsh-whale-widget@0.4.2 dsh-session-superagent@0.10.12 dsh-cost-meter@1.9.85 ds-harness-remote@0.6.7 dsh-pet@0.4.9 dsh-prime-memory@0.26.72 @xmanrui/dsh-im@5.10.0 dsh-mobile-plugin@0.5.97
E
fi
PATH=$HOME/.cache/cordis-check/node-v24.22.3-linux-x64/bin:$PATH exec node defects.mjs
