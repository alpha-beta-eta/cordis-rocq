#!/bin/sh
# 在真实宿主 dsh 0.2.2-rc.5 上复现论文附录 A 的 22 个缺陷并自动判定 (在 WSL 中, 本目录下, 先跑过 setup.sh).
# 用法: sh defects.sh [run|check]   run (默认) 跑全部场景再判定; check 只对已有的输出判定
# 每个场景一个一次性的宿主, 输出在 /tmp/cordis-real-defect-<名字>/, 日志在 /tmp/cordis-real-logs/. JOBS=同时跑几个 (默认 6).
# 新版本的补测 (附录 D, 由 latest.sh 调用): VERSIONS=latest 换成 2026-12-29 的插件版本; DSH_HOST=<目录> 换宿主.
#   输出目录与日志名里的 defect 随之变成 defect-<版本>-<宿主>, 不覆盖上面的.
HERE=$(cd "$(dirname "$0")" && pwd); cd "$HERE"
JOBS=${JOBS:-6}
VERSIONS=${VERSIONS:-paper}
export DEFECTS_PREFIX=defect LOG=
if [ "$VERSIONS" != paper ] || [ "${DSH_HOST:-dsh-host}" != dsh-host ]; then
  DEFECTS_PREFIX=defect-$VERSIONS-${DSH_HOST:-dsh-host}; LOG=$DEFECTS_PREFIX-
  export ALLOW_RISK=1                       # 插件声明的 dsh 版本不一定含这个宿主
fi
[ "$VERSIONS" = latest ] && export PINS=${PINS:-$HERE/locks/plugins-latest.json}
paper() { cat <<E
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
}
latest() { cat <<E
base process-baseline
windows-mcp windows-mcp dsh-windows-mcp@0.2.26
whale whale dsh-whale-widget@0.4.3
dshmarket dshmarket dshmarket@1.89.1
dsh-remote dsh-remote dsh-remote@2.4.0
workbuddy connect-workbuddy dsh-connect-workbuddy@5.43.10
qqbot qqbot @tencent-connect/dsh-qqbot@0.5.6
free-search free-search-reuse dsh-free-search@1.7.0
ops ops-section dsh-ops@0.5.11
mobile mobile-unload dsh-mobile-plugin@0.5.229
im process-im @xmanrui/dsh-im@5.16.1
late-skills remote-late-skills dsh-remote@2.4.0
harness-web remote-harness-webserver ds-harness-remote@0.6.13
token-diet token-diet-late-webserver dsh-token-diet@0.1.0
restarts restart-providers dshmarket@1.89.1 dsh-image-gen@0.15.1 dsh-free-search@1.7.0
pair-ab remote-pair ds-harness-remote@0.6.13 dsh-remote@2.4.0
pair-ba remote-pair dsh-remote@2.4.0 ds-harness-remote@0.6.13
process process-state dsh-whale-widget@0.4.3 dsh-session-superagent@2.0.136 dsh-cost-meter@1.9.140 ds-harness-remote@0.6.13 dsh-pet@0.4.14 dsh-prime-memory@0.37.1 @xmanrui/dsh-im@5.16.1 dsh-mobile-plugin@0.5.229
E
}
if [ "${1:-run}" = run ]; then
  $VERSIONS | xargs -P "$JOBS" -L 1 sh -c 'n=$0; s=$1; shift; mkdir -p /tmp/cordis-real-logs
    l=/tmp/cordis-real-logs/$LOG$n.log
    for t in 1 2 3; do   # 只在从 npm 下载失败时重试; 场景本身的失败不重试
      r=0; sh run.sh $DEFECTS_PREFIX-$n scenarios/$s.json "$@" > $l 2>&1 || r=$?
      [ $r != 0 ] && grep -q "ERR_PNPM_META_FETCH_FAIL\|ERR_PNPM_FETCH_\|ERR_PNPM_TARBALL" $l || break
      echo "download failed for $n (attempt $t)"
    done; echo "ran $n (exit $r)"'
fi
PATH=$HOME/.cache/cordis-check/node-v24.22.3-linux-x64/bin:$PATH exec node defects.mjs
