#!/bin/sh
# dsh-onebot-qq 0.11.0 与它主条目的 EDSL 改写 (edsl/dsh/onebot), 同一个场景 (只差条目 id), 在真实宿主上对照 (在 WSL 中,
# 本目录下). 改写要原插件装着 (业务逻辑是它的发布包), 它的主条目由改写的补丁停用. 宿主跑在只有回环的网络里, 没有 NapCat:
# 场景把两者都改成反向模式 (插件监听 18643), 从进程的句柄看 QQ 那一侧的服务器在不在.
set -e
cd "$(dirname "$0")"
E=$(cd ../../edsl/dsh && pwd)
sh run.sh onebot-qq scenarios/onebot-qq.json dsh-onebot-qq@0.11.0
sh run.sh edsl-onebot-qq scenarios/edsl-onebot-qq.json dsh-onebot-qq@0.11.0 "link:$E/onebot"
