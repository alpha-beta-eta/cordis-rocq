#!/bin/sh
# Replay checker/witnesses on three Cordis copies: dsh 9e7a095 (checker default), veriDSH, and its fork point.
# Usage: VERIDSH=<work dir with prepared vendor/> BASE=<work dir of 87df421be> PLUGINS_ROOT=<plugins> OUT=<dir> sh replay.sh
set -u
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../checker"
mkdir -p "$OUT"
for cfg in default veridsh base; do
  case $cfg in
    default) unset CORDIS_ENTRY ;;
    veridsh) export CORDIS_ENTRY="$VERIDSH/vendor/cordis/src/index.ts" ;;
    base) export CORDIS_ENTRY="$BASE/vendor/cordis/src/index.ts" ;;
  esac
  rm -f /tmp/vhcount.log
  NODE_OPTIONS="--import $here/count.mjs" sh check.sh replay witnesses/*.json > "$OUT/$cfg.txt" 2>&1
  echo "exit=$?" >> "$OUT/$cfg.txt"
  cp /tmp/vhcount.log "$OUT/$cfg.count" 2>/dev/null
done
