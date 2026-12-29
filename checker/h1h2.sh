#!/bin/sh
# 4.4 节与附录 E: 在 checker 里分别检验宿主改动 H1 (登记由宿主托管) 与 H2 (撞名不抛错), 对 26 个插件重跑全部模板.
# 用法 (WSL): sh h1h2.sh <输出目录> [配置...]    需要 PLUGINS_ROOT 与 DSH_ROOT (同 ablation.sh).
#   contrib  两项都加, 全部接口 (论文表 5 的 checker 一栏)     h1-web  只加 H1, 只改 Web 服务器的三个接口
#   h1-all   只加 H1, 全部非托管接口                           h2-all  只加 H2, 全部表
#   h1h2-web 两项都加, 只改 Web 服务器
# 每个配置打印见证数, 以及与 witnesses/ 里 50 个见证的增减.
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$(realpath -m "${1:?usage: sh h1h2.sh <out> [config...]}"); shift
[ -n "$PLUGINS_ROOT" ] && [ -n "$DSH_ROOT" ] || { echo "need PLUGINS_ROOT and DSH_ROOT"; exit 2; }
export CHECK_JOBS=${CHECK_JOBS:-16}
for c in ${*:-contrib h1-web h1-all h2-all h1h2-web}; do
  case $c in
    contrib)  v="CHECK_CONTRIB=1" ;;
    h1-web)   v="CHECK_H1=web" ;;
    h1-all)   v="CHECK_H1=all" ;;
    h2-all)   v="CHECK_H2=all" ;;
    h1h2-web) v="CHECK_H1=web CHECK_H2=web" ;;
    *) echo "unknown config $c"; exit 2 ;;
  esac
  rm -rf "$OUT/$c"; mkdir -p "$OUT/$c"
  env $v CHECK_OUT="$OUT/$c" sh "$HERE/check.sh" check --all > "$OUT/$c.log" 2>&1
  env $v CHECK_OUT="$OUT/$c" sh "$HERE/check.sh" pair ds-harness-remote dsh-remote >> "$OUT/$c.log" 2>&1
  ls "$OUT/$c/witnesses" | sort > "$OUT/$c.now"; ls "$HERE/witnesses" | grep json | sort > "$OUT/$c.base"
  echo "$c: $(wc -l < "$OUT/$c.now") witnesses, $(comm -13 "$OUT/$c.now" "$OUT/$c.base" | wc -l) gone, new: $(comm -23 "$OUT/$c.now" "$OUT/$c.base" | tr '\n' ' ')"
done
