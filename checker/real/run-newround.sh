#!/bin/sh
# 第三轮审计的几条发现在真实宿主上的复现 (在 WSL 中, 本目录下). 场景由 node make-newround.mjs 生成, 说明见那个文件开头.
# 用法: sh run-newround.sh [名字...]   不给名字就全跑: residue team genui vision hindsight
# team 的两个包要 dsh >= 0.2.3-alpha.2, 在 dsh-host-alpha (0.2.3-alpha.4, 见 setup.sh 末尾) 上跑; 其余在基线宿主 0.2.2-rc.5 上.
set -e
cd "$(dirname "$0")"
TOOLS=$HOME/.cache/cordis-check
export PATH=$TOOLS/node-v24.22.3-linux-x64/bin:$PATH
node make-newround.mjs
for n in ${*:-residue team genui vision hindsight}; do
  case $n in
    residue) sh run.sh nr-residue scenarios/nr-residue.json @liustack/modlens@3.27.6 dsh-m@0.12.29 ;;
    team) DSH_HOST=dsh-host-alpha sh run.sh nr-team scenarios/nr-team.json @linxin666/dsh-client-ui-task-board@0.4.22 @linxin666/dsh-client-ui-task-board-team@0.4.22 ;;
    genui)
      sh run.sh nr-genui-ab scenarios/nr-genui-ab.json dsh-genui@0.3.4 @changfenhuang/dsh-genui@0.17.0
      sh run.sh nr-genui-ba scenarios/nr-genui-ba.json @changfenhuang/dsh-genui@0.17.0 dsh-genui@0.3.4 ;;
    vision) sh run.sh nr-vision scenarios/nr-vision.json dsh-vision-router@3.5.0 @anionex/dsh-vision-toolkit@0.1.54 ;;
    hindsight)
      R=/tmp/cordis-hs-repo; rm -rf $R; mkdir -p $R && git -C $R init -q && echo x > $R/a.txt && git -C $R add a.txt && git -C $R -c user.name=t -c user.email=t@t commit -qm init
      HOST_NET_SERVICE="node $PWD/stub-memory.mjs 18787 /tmp/cordis-hs-stub.log" HINDSIGHT_SERVER_MODE=self-hosted HINDSIGHT_API_URL=http://127.0.0.1:18787 sh run.sh nr-hindsight scenarios/nr-hindsight.json @vectorize-io/hindsight-coding-agents@0.9.1
      echo "== 替身服务收到 $(wc -l < /tmp/cordis-hs-stub.log) 个请求"
      # 宿主整棵进程树已被杀掉; 脱离出去的进程还在的话这里能看到 (它做完自己的事, 几秒后退出)
      echo "== 宿主退出后仍在的进程"; pgrep -af 'hindsight-coding-agents/dist/|uvx ' | grep -v pgrep || echo "(无)" ;;
  esac
done
