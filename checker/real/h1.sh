#!/bin/sh
# 4.4 节: 只含 H1 的真实宿主 (登记由宿主托管, 撞名照旧抛错) 与未修改的宿主对照, 8 个路由泄漏缺陷.
# 用法 (WSL, 本目录下, 先跑过 setup.sh paper): sh h1.sh [run|check]    JOBS=同时跑几个 (默认 6)
#   前 5 个插件靠真实的撞名触发启动失败; windows-mcp 与 mobile 是正常停用;
#   free-search 与 whale-tap 由 fault-host.mjs 的宿主注入一个不是重名的错误.
# 输出在 /tmp/cordis-real-h1-<base|h1>-<名字>/, 日志在 /tmp/cordis-real-logs/; 判定在 h1.mjs, 全部符合时退出码为 0.
HERE=$(cd "$(dirname "$0")" && pwd); cd "$HERE"
TOOLS=$HOME/.cache/cordis-check
export PATH=$TOOLS/node-v24.22.3-linux-x64/bin:$PATH
if [ "${1:-run}" = run ]; then
  node contrib-host.mjs "$TOOLS" --h1 && node fault-host.mjs "$TOOLS" || exit 1
  mkdir -p /tmp/cordis-real-logs
  while read -r n s p env; do
    f=${env:+-fault}   # 下面两行的行末不能有空格: xargs -L 1 会当成续行
    echo "base-$n dsh-host$f $s $p${env:+ $env}"
    echo "h1-$n dsh-host-h1$f $s $p${env:+ $env}"
  done <<E | xargs -P "${JOBS:-6}" -L 1 sh -c 'n=$0; h=$1; s=$2; p=$3; shift 3
    env DSH_HOST=$h "$@" sh run.sh h1-$n scenarios/$s.json "$p" > /tmp/cordis-real-logs/h1-$n.log 2>&1; echo "ran $n (exit $?)"'
whale whale dsh-whale-widget@0.4.2
dshmarket dshmarket dshmarket@1.80.0
dsh-remote dsh-remote dsh-remote@1.3.1
workbuddy connect-workbuddy dsh-connect-workbuddy@5.31.0
qqbot qqbot @tencent-connect/dsh-qqbot@0.5.5
windows-mcp windows-mcp dsh-windows-mcp@0.2.11
mobile mobile-unload dsh-mobile-plugin@0.5.97
free-search fault-free-search dsh-free-search@0.9.82 CHECK_FAULT_PATH=/api/dsh-free-search-settings/mutate
whale-tap fault-whale-tap dsh-whale-widget@0.4.2 CHECK_FAULT_TAP=dsh-whale-widget
E
fi
exec node h1.mjs
