#!/bin/sh
# docs/extensions/LAYERS.md stage L4 的四次真实宿主运行 (在 WSL 中, 本目录下): whale 改写回归, 以及两个插件改 dns 解析序的三种写法.
set -e
cd "$(dirname "$0")"
E=$(cd ../../edsl/dsh && pwd)
sh run.sh edsl-whale scenarios/edsl-whale.json "link:$E/whale"
sh run.sh dns-layer scenarios/dns-layer.json "link:$E/whale" "link:$E/dns6"
sh run.sh dns-overwrite scenarios/dns-overwrite.json "link:$E/dns4-ow" "link:$E/dns6-ow"
sh run.sh dns-original scenarios/dns-original.json dsh-whale-widget@0.4.2 "link:$E/dns6-ow"
