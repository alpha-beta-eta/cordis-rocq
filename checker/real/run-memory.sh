#!/bin/sh
# dsh-prime-memory 0.26.72 与它宿主半侧的 EDSL 改写 (edsl/dsh/memory), 同一个场景 (node make-memory.mjs 生成), 在真实宿主上
# 对照 (在 WSL 中, 本目录下). 改写要原插件装着 (业务逻辑与浏览器半侧是它的发布包), 它的条目 dsh-memory 由改写的补丁停用,
# 改写的条目是 edsl-memory (只差条目 id 的两份场景).
set -e
cd "$(dirname "$0")"
E=$(cd ../../edsl/dsh && pwd)
sh run.sh memory-compare scenarios/memory-compare.json dsh-prime-memory@0.26.72
sh run.sh edsl-memory-compare scenarios/edsl-memory-compare.json dsh-prime-memory@0.26.72 "link:$E/memory"
