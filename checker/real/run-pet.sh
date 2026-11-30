#!/bin/sh
# dsh-pet 0.4.9 与它的 EDSL 改写 (edsl/dsh/pet), 同一个场景 (只差条目 id), 在真实宿主上对照 (在 WSL 中, 本目录下).
# 改写要原插件装着 (业务逻辑是它随包发布的源码, 依赖由宿主装好), 它的条目由改写的补丁停用.
set -e
cd "$(dirname "$0")"
E=$(cd ../../edsl/dsh && pwd)
sh run.sh pet scenarios/pet.json dsh-pet@0.4.9
sh run.sh edsl-pet scenarios/edsl-pet.json dsh-pet@0.4.9 "link:$E/pet"
