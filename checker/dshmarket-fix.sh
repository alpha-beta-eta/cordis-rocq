#!/bin/sh
# 4.3 节末尾: dshmarket 1.80.0 每次重启 webServer 多出一个 fiber, 是因为 inject 回调里用了外层的 ctx.
# 在副本里只改这一处 (lib/index.js:375), 再看提供者重启的两个见证是否消失.
# 用法 (WSL): sh dshmarket-fix.sh <输出目录>    需要 PLUGINS_ROOT 与 DSH_ROOT.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$(realpath -m "${1:?usage: sh dshmarket-fix.sh <out>}")
rm -rf "$OUT"; mkdir -p "$OUT/plugins"
cp -r "$PLUGINS_ROOT/dshmarket" "$OUT/plugins/"
f=$OUT/plugins/dshmarket/1.80.0/package/lib/index.js
[ "$(grep -c 'installMarketSettings(ctx, resolved)' "$f")" = 1 ] || { echo "anchor not found in $f"; exit 2; }
sed -i 's/installMarketSettings(ctx, resolved)/installMarketSettings(host, resolved)/' "$f"
for v in original fixed; do
  [ $v = fixed ] && export PLUGINS_ROOT=$OUT/plugins
  CHECK_TEMPLATES=restart CHECK_OUT=$OUT/$v sh "$HERE/check.sh" check dshmarket > "$OUT/$v.log" 2>&1 || true
  echo "$v: $(node -p "const s = require('$OUT/$v/summary-check.json'); s.witnesses.length + ' restart witnesses ' + s.witnesses.join(' ')")"
done
