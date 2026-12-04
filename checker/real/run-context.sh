#!/bin/sh
# dsh-context 0.87.1 与它宿主半侧的 EDSL 改写 (edsl/dsh/context), 同一个场景 (只差条目 id), 在真实宿主上对照 (在 WSL 中, 本目录下).
# 改写要原插件装着 (业务逻辑是它的发布包, 依赖 zod 由宿主装好), 它的条目由改写的补丁停用.
set -e
cd "$(dirname "$0")"
E=$(cd ../../edsl/dsh && pwd)
sh run.sh context scenarios/context.json dsh-context@0.87.1
sh run.sh edsl-context scenarios/edsl-context.json dsh-context@0.87.1 "link:$E/context"
