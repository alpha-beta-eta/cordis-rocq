#!/bin/sh
# zhu1090093659/dsh-web 的 issue 草稿在最新发布版 (@linxin666/* 0.4.23) 上的复现 (在 WSL 中, 本目录下). 场景由 node make-recheck-web.mjs 生成,
# 说明见那个文件开头. 这些包要 dsh >= 0.2.3-alpha.4, 在 dsh-host-alpha (见 setup.sh 末尾) 上跑.
# 用法: sh run-recheck-web.sh [名字...]   不给名字就全跑: team ledger agents archive archive-ctl archive-late
set -e
cd "$(dirname "$0")"
TOOLS=$HOME/.cache/cordis-check
export PATH=$TOOLS/node-v24.22.3-linux-x64/bin:$PATH
node make-recheck-web.mjs
V=0.4.23
for n in ${*:-team ledger agents archive archive-ctl archive-late}; do
  case $n in
    team) DSH_HOST=dsh-host-alpha sh run.sh rl-web-team scenarios/rl-web-team.json @linxin666/dsh-client-ui-task-board@$V @linxin666/dsh-client-ui-task-board-team@$V ;;
    ledger) DSH_HOST=dsh-host-alpha sh run.sh rl-web-ledger scenarios/rl-web-ledger.json @linxin666/dsh-client-ui-task-board@$V ;;
    # dsh-agents 先单独装, 再装全家桶 (全家桶又以 web-ui-agents 行挂同一个包)
    agents) DSH_HOST=dsh-host-alpha sh run.sh rl-web-agents scenarios/rl-web-agents.json @linxin666/dsh-agents@$V @linxin666/dsh-web-all@$V ;;
    archive|archive-ctl|archive-late) DSH_HOST=dsh-host-alpha sh run.sh rl-web-$n scenarios/rl-web-$n.json @linxin666/dsh-session-archive@$V ;;
  esac
done
