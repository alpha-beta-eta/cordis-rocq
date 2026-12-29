#!/bin/sh
# 在真实的 dsh 宿主上跑一个场景 (在 WSL 中运行).
# 用法: sh run.sh <名字> <场景.json> <插件>...
#   插件写成 npm 规格 (如 dsh-windows-mcp@0.2.11), 按给定次序装进一个全新的 web profile;
#   驱动插件最后装. 宿主的 DSH_HOME 与 HOME 都在 /tmp/cordis-real-<名字> 下, 不碰你自己的 dsh.
# 需要: ~/.cache/cordis-check 下的 Node 24, pnpm (corepack) 与 npm 装好的 @deepseek-ai/dsh (见 README).
set -e
NAME=$1; SCENARIO=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); shift 2
HERE=$(cd "$(dirname "$0")" && pwd)
TOOLS=$HOME/.cache/cordis-check
export PATH=$TOOLS/bin:$TOOLS/node-v24.22.3-linux-x64/bin:$PATH
ROOT=/tmp/cordis-real-$NAME
rm -rf "$ROOT"; mkdir -p "$ROOT/home" "$ROOT/dsh"
# corepack 的版本记录 (setup.sh 固定的 pnpm 11.28.5) 在原来的 HOME 下; 换 HOME 之前指过去, 也不许它自己取最新版
export COREPACK_HOME=${COREPACK_HOME:-$HOME/.cache/node/corepack} COREPACK_DEFAULT_TO_LATEST=0
export DSH_HOME=$ROOT/dsh HOME=$ROOT/home XDG_DATA_HOME=$TOOLS/xdg   # pnpm 的包存储跨运行共用
cd "$TOOLS/${DSH_HOST:-dsh-host}"                   # DSH_HOST=dsh-host-contrib: E6f 的贡献键宿主 (见 contrib-host.mjs)
# DSH_BIN=<CLI 入口>: 不用 npm 装的 dsh, 直接以 node 跑这个入口 (如自己构建的 veriDSH 的 apps/cli/lib/vdsh.js)
BIN=${DSH_BIN:-$PWD/node_modules/@deepseek-ai/dsh/lib/bin.js}
DSH="node $BIN"
$DSH web --help > /dev/null                      # 生成 profile
# ALLOW_RISK=1: 插件声明的 dsh 版本不含这个宿主 (如 0.2.x 的插件装进 0.3) 时宿主拒装; 对每个 npm 规格开按版本的豁免
# (dsh plugin allow-version --accept-risk) 再装, 用来看旧插件与它们的改写在新宿主上怎样. 豁免记在这个一次性的 DSH_HOME 里
if [ -n "$ALLOW_RISK" ]; then
  V=$($DSH --version)
  for p in "$@"; do case "$p" in link:*) ;; *) $DSH plugin --profile web allow-version "$p" --dsh-version "$V" --accept-risk > "$ROOT/allow.log" 2>&1 || { cat "$ROOT/allow.log"; exit 1; } ;; esac; done
fi
# 间接依赖按 locks/plugins.json (或 PINS 指定的清单) 取版本 (UNPINNED=1 关掉), 装完核对; 对不上就不跑
export PINS=${PINS:-$HERE/locks/plugins.json}
PROFILE=$DSH_HOME/profiles/web
[ -n "$UNPINNED" ] || { cp "$HERE/locks/pnpmfile.cjs" "$PROFILE/.pnpmfile.cjs"; export CHECK_REAL_PINS=$PINS; }
for p in "$@"; do $DSH plugin --profile web add --ignore-scripts "$p" > "$ROOT/add.log" 2>&1 || { cat "$ROOT/add.log"; exit 1; }; done
cp -r "$HERE/driver" "$ROOT/driver"
$DSH plugin --profile web add --ignore-scripts "link:$ROOT/driver" > "$ROOT/add.log" 2>&1 || { cat "$ROOT/add.log"; exit 1; }
[ -n "$UNPINNED" ] || YAML_FROM=$TOOLS/dsh-host node "$HERE/locks/pins.mjs" verify "$PROFILE/pnpm-lock.yaml"
export CHECK_REAL_SCENARIO=$SCENARIO CHECK_REAL_OUT=$ROOT/out.json
# 宿主跑在只有回环接口的网络命名空间里 (需要 root, WSL 默认就是): 插件连不上任何外部地址,
# 驱动经 127.0.0.1 访问宿主不受影响. 插件的安装在这之前, 在命名空间外完成.
# HOST_NODE_ARGS 给了时不经 npx, 直接以 node $HOST_NODE_ARGS 起宿主 (如 SES lockdown 的预加载, 只作用在宿主进程上)
HOSTCMD="$DSH web --no-open --port 0"
[ -n "$HOST_NODE_ARGS" ] && HOSTCMD="node $HOST_NODE_ARGS $BIN web --no-open --port 0" && echo "== host: $HOSTCMD"
if [ "$(id -u)" = 0 ] && command -v unshare > /dev/null; then
  # HOST_NET_SERVICE: 在宿主的网络命名空间里, 宿主之外先起一个服务 (脱离出去, 不在宿主的进程树里)
  unshare -n sh -c "ip link set lo up; ${HOST_NET_SERVICE:+(setsid $HOST_NET_SERVICE > /dev/null 2>&1 &);} exec $HOSTCMD" > "$ROOT/host.log" 2>&1 &
  echo "== host network: loopback only"
else
  $HOSTCMD > "$ROOT/host.log" 2>&1 &
  echo "== host network: NOT isolated (needs root for unshare -n)"
fi
PID=$!
i=0
while [ $i -lt 240 ]; do
  sleep 1; i=$((i+1))
  if grep -q '"op": "done"' "$ROOT/out.json" 2>/dev/null; then break; fi
  if ! kill -0 $PID 2>/dev/null; then echo "host exited early"; break; fi
done
# 宿主进程树: unshare -> sh -> npx -> node; 整棵杀掉.
kill_tree() { for c in $(pgrep -P "$1"); do kill_tree "$c"; done; kill -"$2" "$1" 2>/dev/null || true; }
kill_tree $PID TERM; sleep 2; kill_tree $PID KILL
echo "== bundles: $(node -e "console.log(require('$DSH_HOME/profiles/web/package.json').dsh.profile.bundles.join(' > '))")"
echo "== driver log ($ROOT/out.json)"; node "$HERE/show.mjs" "$ROOT/out.json" 2>/dev/null || echo "(none)"
echo "== host log tail ($ROOT/host.log)"; tail -25 "$ROOT/host.log"
