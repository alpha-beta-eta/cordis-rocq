#!/bin/sh
# 附录 E: 能在 checker 中运行的 24 个基准插件两两组合 (276 对), 各测两种安装次序.
# 用法 (WSL): sh pairs.sh <输出目录>    需要 PLUGINS_ROOT 与 DSH_ROOT (同 ablation.sh). JOBS=同时跑几对 (默认 8).
# 每对的见证与报告在 <输出目录>/<a>+<b>/; 最后由 pairs-report.mjs 归类, 写 <输出目录>/pairs.md.
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$(realpath -m "${1:?usage: sh pairs.sh <out>}"); mkdir -p "$OUT"
[ -n "$PLUGINS_ROOT" ] && [ -n "$DSH_ROOT" ] || { echo "need PLUGINS_ROOT and DSH_ROOT"; exit 2; }
export OUT HERE CHECK_JOBS=${CHECK_JOBS:-2}
# 去掉装不上的 dsh-archive-manager 与没有 ACTIVE fiber 的 dsh-mnemon (见 REPRODUCE.md 第 3 步)
ls "$PLUGINS_ROOT" | grep -v -x -e michengai__dsh-archive-manager -e dsh-mnemon | sort |
  awk '{ n[NR] = $0 } END { for (i = 1; i <= NR; i++) for (j = i + 1; j <= NR; j++) print n[i], n[j] }' |
  xargs -P "${JOBS:-8}" -L 1 sh -c 'd="$OUT/$0+$1"; rm -rf "$d"; mkdir -p "$d"
    CHECK_OUT="$d" sh "$HERE/check.sh" pair "$0" "$1" > "$d/log" 2>&1 || true'
exec node "$HERE/pairs-report.mjs" "$OUT"
