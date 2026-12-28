#!/bin/sh
# 真实宿主上 22 个缺陷以外的全部场景: 第三轮定向复现, 提交 issue 前的复测, 宿主改动后的对照, 模板之外的序列 (P1-P5) 等.
# 用法 (WSL, 本目录下, 先跑过 setup.sh paper): sh rest.sh <输出目录> [名字...]   JOBS=同时跑几个 (默认 6)
# 没有自动判定: 每个场景的输出在 <输出目录>/<名字>.log, 对照 ../REPRODUCE.md 第 6 步的表来读.
HERE=$(cd "$(dirname "$0")" && pwd); cd "$HERE"
OUT=$(realpath -m "$1"); shift; mkdir -p "$OUT"
TOOLS=$HOME/.cache/cordis-check
export PATH=$TOOLS/node-v24.22.3-linux-x64/bin:$PATH OUT HERE ONLY=" $* "
node contrib-host.mjs "$TOOLS" || exit 1      # c-* 用的改动后的宿主
# 有的脚本会重写 scenarios/, 所以每个场景用自己的一份目录
grep -v '^#' <<L | xargs -d '\n' -P "${JOBS:-6}" -I{} sh -c '
  set -- {}; n=$1; shift
  [ "$ONLY" = "  " ] || case "$ONLY" in *" $n "*) ;; *) exit 0 ;; esac
  D=$(mktemp -d); cp -r "$HERE" "$D/real"; cd "$D/real"
  env "$@" > "$OUT/$n.log" 2>&1; echo "ran $n (exit $?)"; rm -rf "$D"'
# 第三轮
nr-residue sh run-newround.sh residue
nr-team sh run-newround.sh team
nr-genui sh run-newround.sh genui
nr-vision sh run-newround.sh vision
nr-hindsight sh run-newround.sh hindsight
# 提交 issue 前的复测
web-team sh run-recheck-web.sh team
web-ledger sh run-recheck-web.sh ledger
web-agents sh run-recheck-web.sh agents
web-archive sh run-recheck-web.sh archive
web-archive-ctl sh run-recheck-web.sh archive-ctl
web-archive-late sh run-recheck-web.sh archive-late
misc-vision sh run-recheck-misc.sh vision
misc-wallpaper sh run-recheck-misc.sh wallpaper
misc-market sh run-recheck-misc.sh market
# 宿主改动之后
c-whale DSH_HOST=dsh-host-contrib sh run.sh whale-contrib scenarios/whale.json dsh-whale-widget@0.4.2
c-dshmarket DSH_HOST=dsh-host-contrib sh run.sh dshmarket-contrib scenarios/dshmarket.json dshmarket@1.80.0
c-dsh-remote DSH_HOST=dsh-host-contrib sh run.sh dsh-remote-contrib scenarios/dsh-remote.json dsh-remote@1.3.1
c-workbuddy DSH_HOST=dsh-host-contrib sh run.sh workbuddy-contrib scenarios/connect-workbuddy.json dsh-connect-workbuddy@5.31.0
c-qqbot DSH_HOST=dsh-host-contrib sh run.sh qqbot-contrib scenarios/qqbot.json @tencent-connect/dsh-qqbot@0.5.5
c-windows-mcp DSH_HOST=dsh-host-contrib sh run.sh wmcp-contrib scenarios/windows-mcp.json dsh-windows-mcp@0.2.11
c-mobile DSH_HOST=dsh-host-contrib sh run.sh mobile-contrib scenarios/mobile-unload.json dsh-mobile-plugin@0.5.97
c-free-search DSH_HOST=dsh-host-contrib sh run.sh free-search-contrib scenarios/free-search-reuse.json dsh-free-search@0.9.82
c-restarts DSH_HOST=dsh-host-contrib sh run.sh restarts-contrib scenarios/webserver-restarts.json dsh-token-diet@0.1.0 dshmarket@1.80.0
b-restarts sh run.sh webserver-restarts scenarios/webserver-restarts.json dsh-token-diet@0.1.0 dshmarket@1.80.0
# 模板之外的序列
p1-handover sh run.sh p1-handover scenarios/remote-handover.json ds-harness-remote@0.6.7 dsh-remote@1.3.1
p2-whale sh run.sh p2-whale scenarios/p2-whale.json dsh-whale-widget@0.4.2
p2-dshmarket sh run.sh p2-dshmarket scenarios/p2-dshmarket.json dshmarket@1.80.0
p2-dsh-remote sh run.sh p2-dsh-remote scenarios/p2-dsh-remote.json dsh-remote@1.3.1
p2-workbuddy sh run.sh p2-workbuddy scenarios/p2-connect-workbuddy.json dsh-connect-workbuddy@5.31.0
p2-qqbot sh run.sh p2-qqbot scenarios/p2-qqbot.json @tencent-connect/dsh-qqbot@0.5.5
p3-memory sh run.sh p3-memory scenarios/p3-memory.json dsh-prime-memory@0.26.72
p3-superagent sh run.sh p3-superagent scenarios/p3-superagent.json dsh-session-superagent@0.10.12
p3-dshmarket sh run.sh p3-dshmarket scenarios/p3-dshmarket.json dshmarket@1.80.0
p4-index sh run.sh whale-index-inject scenarios/whale-index-inject.json dsh-whale-widget@0.4.2
p5-memory sh run.sh memory-tool-groups scenarios/memory-tool-groups.json dsh-prime-memory@0.26.72
# 其他: 误报复核, 服务晚到, 级联
mobile-restart sh run.sh mobile-restart scenarios/mobile-restart.json dsh-mobile-plugin@0.5.97
im-late sh run.sh im-late-controllers scenarios/im-late-controllers.json @xmanrui/dsh-im@5.10.0
cascade sh run.sh cascade scenarios/cascade.json dshmarket@1.80.0 dsh-image-gen@0.11.4 dsh-free-search@0.9.82
L
