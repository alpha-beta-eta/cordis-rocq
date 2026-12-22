#!/bin/sh
# 反例: key, react, 三个 port_*、scope_outside、entry_outside、mount_outside、prim_arity 与两个 layer_* 应当在类型检查时被拒绝
# (escape 除外, 见文件注释: 它通过类型检查, 生成时抛异常); partial、early 与 cycle 由分析器拒绝 (其余分析器反例由 check.sh 跑).
# 哪一条没被拒绝即以非零退出; 每条被拒绝的打一行 "rejected ...".
cd "$(dirname "$0")"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp sym.ml keys.ml interp.ml dsh.ml lab.ml bad/*.ml "$T"
cd "$T"
ocamlc -c sym.ml keys.ml interp.ml dsh.ml lab.ml || exit 1
for f in key react port_read port_provide port_shape scope_outside entry_outside mount_outside prim_arity layer_value layer_shape; do
  echo "== bad/$f.ml"
  if ocamlc -c "$f.ml" >err 2>&1; then echo "bad/$f.ml 不应通过类型检查"; exit 1; fi
  grep -v '^ *[0-9]* |' err | grep -v '^ *\^' | head -8
  grep -q '^Error' err || { echo "bad/$f.ml 没有报类型错误:"; cat err; exit 1; }
  echo "rejected bad/$f.ml: $(grep -m1 '^Error' err)"
done
echo "== bad/escape.ml (run)"
ocamlc -c escape.ml || { echo "bad/escape.ml 应当通过类型检查"; exit 1; }
if ocamlc -o esc sym.cmo keys.cmo interp.cmo escape.cmo && ./esc >err 2>&1; then echo "bad/escape.ml 不应生成成功"; exit 1; fi
head -2 err
echo "rejected bad/escape.ml at generation: $(head -1 err)"
cd - >/dev/null
for s in partial early cycle; do
  echo "== $s"
  if "${DUNE_BUILD_DIR:-_build}/default/gen.exe" "$s" "$T"; then echo "$s 不应通过分析"; exit 1; fi
  echo "rejected $s by analysis"
done
