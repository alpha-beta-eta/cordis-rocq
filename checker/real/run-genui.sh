#!/bin/sh
# dsh-genui 0.3.4 与它宿主半侧的 EDSL 改写 (edsl/dsh/genui), 同一个场景 (只差条目 id, node make-genui.mjs 生成), 在真实宿主上
# 对照 (在 WSL 中, 本目录下). 改写要原插件装着 (业务逻辑与浏览器半侧是它的发布包), 它的条目由改写的补丁停用.
set -e
cd "$(dirname "$0")"
E=$(cd ../../edsl/dsh && pwd)
sh run.sh genui scenarios/genui.json dsh-genui@0.3.4
sh run.sh edsl-genui scenarios/edsl-genui.json dsh-genui@0.3.4 "link:$E/genui"
