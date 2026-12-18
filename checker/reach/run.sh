#!/bin/sh
# 在 WSL 中运行本目录的脚本. 默认用 dsh 自带的 Cordis; 设 CORDIS_ENTRY 换用别的源码, 如
#   CORDIS_ENTRY=/mnt/d/cordis-latest/packages/core/src/index.ts sh run.sh fresh_cases.mjs
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
for f in "${@:-twice.mjs twice_rank.mjs fresh_cases.mjs}"; do
  for g in $f; do
    node --import "$HERE/../register.mjs" "$g"
  done
done
