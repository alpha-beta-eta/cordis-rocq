#!/bin/sh
# dsh-ops 0.5.5 与它宿主半侧的 EDSL 改写 (edsl/dsh/ops), 同一个场景 (只差条目 id), 在真实宿主上对照 (在 WSL 中, 本目录下).
# 改写要原插件装着 (业务逻辑是它的发布包), 它的条目由改写的补丁停用.
set -e
cd "$(dirname "$0")"
E=$(cd ../../edsl/dsh && pwd)
S=${1:-agent}
sh run.sh ops-$S scenarios/ops-$S.json dsh-ops@0.5.5
sh run.sh edsl-ops-$S scenarios/edsl-ops-$S.json dsh-ops@0.5.5 "link:$E/ops"
