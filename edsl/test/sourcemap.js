// Racket 前端生成的 source map (edsl/EDSL.md 7): 生成的 JS 指回 EDSL 源码.
// 用法: node --enable-source-maps test/sourcemap.js out/racket/examples.js [out/racket/dsh.js ...]
//   1. 解码 <名字>.js.map 的 mappings: 每个带位置的生成行指向的源码行, 要写着与这一行对应的那种语句
//      (I.put 对 put, I.spawn 对 spawn, const 插件 = { 对 define-plugin, ...); 有位置的行要覆盖全部指令行;
//   2. 在生成的插件体里抛一个错 (examples.js 的 pet: 把 undefined 当成读到的 config), 打开 source map 时
//      栈里的位置是 examples.rkt 里那条语句, 不是生成的 JS.
"use strict";
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert");

const B64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
function decodeVlq(seg) {
  const out = [];
  let v = 0, shift = 0;
  for (const ch of seg) {
    const d = B64.indexOf(ch);
    v += (d & 31) << shift;
    if (d & 32) { shift += 5; continue; }
    out.push(v & 1 ? -(v >> 1) : v >> 1);
    v = 0; shift = 0;
  }
  return out;
}
// 生成行 (从 0 计) -> { src, line (从 0 计), col }
function decode(map) {
  const res = new Map();
  let si = 0, sl = 0, sc = 0;
  map.mappings.split(";").forEach((ln, g) => {
    for (const seg of ln.split(",").filter(Boolean)) {
      const [, dsi, dsl, dsc] = decodeVlq(seg);
      si += dsi; sl += dsl; sc += dsc;
      res.set(g, { src: map.sources[si], line: sl, col: sc });
    }
  });
  return res;
}

// 生成行的样子 -> 源码那一行开头要写的 (列之后的文本)
const KINDS = [
  // 插件模板展开出的插件指向调用处 (edsl/PROTOTYPE.md 10.50), 即 (模板名 实参 ...)
  [/^const [A-Za-z_0-9$]+ = \{$/, /^\((define-plugin|[a-z][a-z0-9-]*) /],
  [/^yield I\.put\(/, /^\(put /],
  // 依赖块 (edsl/PARTS.md): 它的 provide (环境键 外层/块名%env)、spawn 与块里读环境的一行都指向 (part ...)
  [/^(yield I\.provide|const x\d+ = yield I\.read)\("[^"]+%env"/, /^\((part|[a-z0-9-]+ <- read) /],
  [/^yield I\.spawn\([a-z_0-9]+\$/i, /^\((part|[a-z0-9-]+ <- read) /],
  // 调用期读取 (PARTS.md 第 3 节): 单元格与放进服务的一行指向 (x <- read k), 块里的视图指向 (part ...); 手写的指向 resource
  [/^const x\d+ = yield I\.resource\(prim\("cell(-set)?"/, /^\((part|[a-z0-9-]+ <- (read|resource)|resource) /],
  [/^yield I\.provide\(/, /^\(provide /],
  [/^yield I\.spawn\(/, /^\(spawn /],
  [/^yield I\.mount\(/, /^\(mount /],
  [/^yield I\.on\(/, /^\(on /],
  [/^yield I\.each\(/, /^\(each /],
  [/^yield I\.emit\(/, /^\(emit /],
  [/^yield I\.updateData\(/, /^\(update-data /],
  [/^yield I\.fail\(/, /^\(fail /],
  [/^yield I\.try\(/, /^\(try /],   // 选择点 (edsl/FREER.md 22)
  [/^yield I\.par\(/, /^\(par /],   // 并发 (edsl/FREER.md 25)
  [/^const x\d+ = (?!yield )/, /^\(loop /],   // 有界循环的列表 (edsl/FREER.md 24)
  [/^const x\d+ = yield I\.read\(/, /^\([a-z0-9-]+ <- read /],
  [/^const x\d+ = yield I\.readOpt\(/, /^\([a-z0-9-]+ <- read [^\s()]+\)/],
  [/^const x\d+ = yield I\.await\(/, /^\([a-z0-9-]+ <- read [^\s()]+ #:wait\)/],   // 加载中途等待 (edsl/FREER.md 26)
  [/^const x\d+ = yield I\.entry\(\)/, /^\([a-z0-9-]+ <- read entry\)/],
  [/^const x\d+ = yield I\.data\(\)/, /^\([a-z0-9-]+ <- read data\)/],
  [/^const x\d+ = yield I\.ext\(/, /^\([a-z0-9-]+ <- read \(world /],
  [/^const x\d+ = yield I\.observe\(/, /^\([a-z0-9-]+ <- read \(world /],
  [/^const x\d+ = yield I\.resource\(/, /^\(([a-z0-9-]+ <- )?resource /],
  [/^if \(/, /^\((when|if) /],
  [/^L\d+: \{$/, /^\((when|if|platform-case|loop) /],
  [/^const L\d+ = \(\) => \{$/, /^\((when|if|platform-case|try|loop|par) /],   // freer 形式的顺序组合 (edsl/FREER.md 21)
];
// freer 形式 (#:rewind 的插件) 的指令行 return { op: I.x(…), next: (x1) => { 读作生成器形式的 const x1 = yield I.x(…)
const asGenLine = (l) => {
  if (!l.startsWith("return { op: I.")) return l;
  const bind = /next: \((x\d+)\) => \{$/.exec(l);
  return (bind ? `const ${bind[1]} = yield ` : "yield ") + l.slice("return { op: ".length);
};
// 指令行: 每一条都要有位置 (关选择点的 I.endTry() 是生成的, 不对应语句)
const INSTR = /^(yield I\.(?!endTry|fail\("loop: )|const x\d+ = yield I\.)/;

let checks = 0;
const ok = (msg) => { checks++; console.log(`ok - ${msg}`); };

for (const file of process.argv.slice(2)) {
  const js = fs.readFileSync(file, "utf8").split("\n");
  const mapFile = `${file}.map`;
  assert.ok(fs.existsSync(mapFile), `${mapFile} missing`);
  assert.strictEqual(js.at(-2), `//# sourceMappingURL=${path.basename(file)}.map`);
  const map = JSON.parse(fs.readFileSync(mapFile, "utf8"));
  assert.strictEqual(map.version, 3);
  assert.strictEqual(map.file, path.basename(file));
  const at = decode(map);
  const sources = map.sources.map((s) => fs.readFileSync(path.join(path.dirname(mapFile), s), "utf8").split("\n"));
  let mapped = 0;
  js.forEach((raw, g) => {
    const l = asGenLine(raw.trim());
    const loc = at.get(g);
    if (INSTR.test(l)) assert.ok(loc, `${file}:${g + 1} has no source position: ${l}`);
    if (!loc) return;
    const src = sources[map.sources.indexOf(loc.src)][loc.line].slice(loc.col);
    const kind = KINDS.find(([gen]) => gen.test(l));
    assert.ok(kind, `${file}:${g + 1} is mapped but is not a statement: ${l}`);
    assert.match(src, kind[1], `${file}:${g + 1} (${l}) maps to ${loc.src}:${loc.line + 1}: ${src}`);
    mapped++;
  });
  ok(`${path.basename(file)}: ${mapped} 个生成行都指向写着同一种语句的源码 (${map.sources.join(", ")}), 指令行全都有位置`);
}

// 栈里的位置: 只对 examples.js (它有 pet)
const ex = process.argv.slice(2).find((f) => path.basename(f) === "examples.js");
if (ex) {
  const { pet } = require(path.resolve(ex));
  const g = pet.body();
  g.next(); // 交出 readOpt("config")
  let err;
  // 读到的值取 enabled 时抛 TypeError (present? 把 undefined 也当缺席, 所以交一个取字段就抛错的值)
  const bad = new Proxy({}, { get() { throw new TypeError("field read failed"); } });
  try { g.next(bad); } catch (e) { err = e; }
  assert.ok(err instanceof TypeError, "expected a TypeError from the generated body");
  const frame = err.stack.split("\n").find((s) => /examples\.(rkt|js)/.test(s));
  assert.match(frame, /racket[\\/]examples\.rkt:34:\d+/, `stack frame should point into examples.rkt: ${frame}`);
  ok(`开着 source map, 插件体里的错指向 EDSL 源码: ${frame.trim().replace(/^at /, "")}`);
}

console.log(`${checks} checks passed`);
