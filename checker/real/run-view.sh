#!/bin/sh
# deep-view 0.1.2 与它宿主半侧的 EDSL 改写 (edsl/dsh/view), 同一个场景 (只差条目 id), 在真实宿主上对照 (在 WSL 中, 本目录下).
# 改写要原插件装着 (业务逻辑是它的发布包), 它的条目由改写的补丁停用.
set -e
cd "$(dirname "$0")"
E=$(cd ../../edsl/dsh && pwd)
sh run.sh deep-view scenarios/deep-view.json deep-view@0.1.2
sh run.sh edsl-deep-view scenarios/edsl-deep-view.json deep-view@0.1.2 "link:$E/view"
