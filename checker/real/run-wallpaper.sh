#!/bin/sh
# dsh-plugin-wallpaper-engine 1.4.3 主行与它的 EDSL 改写 (edsl/dsh/wallpaper), 同一个场景 (只差条目 id), 在真实宿主上对照
# (在 WSL 中, 本目录下). 改写要原插件装着 (业务逻辑与八个子包行都是它的), 它的主行由改写的补丁停用.
set -e
cd "$(dirname "$0")"
E=$(cd ../../edsl/dsh && pwd)
sh run.sh wallpaper-engine scenarios/wallpaper-engine.json dsh-plugin-wallpaper-engine@1.4.3
sh run.sh edsl-wallpaper-engine scenarios/edsl-wallpaper-engine.json dsh-plugin-wallpaper-engine@1.4.3 "link:$E/wallpaper"
