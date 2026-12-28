#!/bin/sh
# 备好重放用的 Cordis 源码: veriDSH 的 (带内核) 与它分叉点的 (不带内核), 以及各自补回 ctx.root 的副本 (<名字>-root).
# dsh 0.2.3-alpha.1 (提交 1511a6ed44, 2026-11-05) 起的 Cordis 去掉了 ctx.root (改用 ctx[Context.root]), 用它的旧插件一启动就失败; 副本只加回这一个别名, 用来排除这个因素.
# 用法: sh prepare.sh <已构建的 veriDSH 检出> <工作目录>
set -eu
V=$1; W=$2
[ "$(git -C "$V" status --porcelain | wc -l)" = 0 ] || { echo "veriDSH checkout is not clean" >&2; exit 1; }
[ ! -e "$W/veridsh" ] && [ ! -e "$W/base" ] || { echo "$W already prepared" >&2; exit 1; }
mkdir -p "$W/veridsh/vendor" "$W/base"
git -C "$V" archive 87df421be vendor/cordis vendor/cosmokit | tar x -C "$W/base"
cp -r "$V/vendor/cordis" "$V/vendor/cosmokit" "$V/vendor/vharness-dist" "$W/veridsh/vendor/"
rm -rf "$W"/veridsh/vendor/*/node_modules
[ -d "$W/veridsh/vendor/cordis/src/verified" ] || { echo "no src/verified: build veriDSH first" >&2; exit 1; }
for c in veridsh base; do
  cp -r "$W/$c" "$W/$c-root"
  f=$W/$c-root/vendor/cordis/src/context.ts
  [ "$(grep -c '^    this\[symbols.root\] = self$' "$f")" = 1 ] || { echo "$f: unexpected constructor" >&2; exit 1; }
  sed -i 's/^    this\[symbols.root\] = self$/&\n    ;(this as any).root = self/' "$f"
done
{ echo "veridsh $(git -C "$V" rev-parse HEAD)"; echo "base $(git -C "$V" rev-parse 87df421be)"; sha256sum "$W/veridsh/vendor/vharness-dist/sdk/dsh/vh_dsh_wasm.wasm"; } | tee "$W/SOURCES"
