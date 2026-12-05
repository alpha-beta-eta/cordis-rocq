#!/bin/sh
# dsh-token-diet 0.1.0 与它宿主半侧的 EDSL 改写 (edsl/dsh/diet), 同一个场景 (只差条目 id), 在真实宿主上对照 (在 WSL 中, 本目录下).
# 改写要原插件装着 (业务逻辑是它的发布包), 它的条目由改写的补丁停用.
set -e
cd "$(dirname "$0")"
E=$(cd ../../edsl/dsh && pwd)
sh run.sh token-diet scenarios/token-diet-late-webserver.json dsh-token-diet@0.1.0
sh run.sh edsl-token-diet scenarios/edsl-token-diet.json dsh-token-diet@0.1.0 "link:$E/diet"
