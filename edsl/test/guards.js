"use strict";
// 用法: node test/guards.js out/racket/guards.js out/racket/guards.analysis
// 分析器报出的经过否定的环 (edsl/PROTOTYPE.md 10.51) 与运行时 (runtime/rt.js 的 effective, 10.33) 对照: guards 这组插件的
// 贡献都无条件在场, 所以静态的多重集就是运行时的多重集. 装上全部插件之后, 分析报告里 unstratified 行列出的名字
// (环上的与 also 里的) 读出来恰好是 unstratified, 别的名字都不是.

const fs = require("fs");
const path = require("path");
const assert = require("assert");
const { Manager } = require("../runtime/rt.js");

const P = require(path.resolve(process.argv[2]));
const lines = fs.readFileSync(process.argv[3], "utf8").split("\n").filter((l) => l.startsWith("unstratified "));

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

// 节点 -> resolve 的参数: "x" 是公开名, "x (in p)" 是 p 的私有名
function nodeOf(s) {
  const m = /^(.+) \(in (.+)\)$/.exec(s);
  return m ? { name: m[1], public: false, tag: m[2] } : { name: s, public: true };
}
const reported = new Set();
for (const l of lines) {
  const m = /^unstratified ([^:]+): (.+) \(by [^)]+\)(?: \(also: (.+)\))?$/.exec(l);
  assert.ok(m, `bad line: ${l}`);
  assert.strictEqual(m[1], "tools");
  for (const n of m[2].split(/ -(?:not-)?> /)) reported.add(n);
  if (m[3]) for (const n of m[3].split(", ")) reported.add(n);
}

const m = new Manager();
for (const p of Object.values(P)) m.install(p);
m.settle();
const kind = (n) => { const { name, ...o } = nodeOf(n); return m.resolve("tools", name, o).kind; };

check(`分析器报出的 ${reported.size} 个名字 (${[...reported].join("、")}) 在运行时都读作 unstratified`, () => {
  assert.ok(reported.size > 0);
  for (const n of reported) assert.strictEqual(kind(n), "unstratified", n);
});

check("没有报的名字都不是 unstratified: 分层的否定 (ls 在 exa 在场时不生效)、只有正条件的环、守卫不是字面量的", () => {
  const others = ["exa", "ls", "p", "q", "v", "w"];
  for (const n of others) assert.ok(!reported.has(n), n);
  // v: opaque 的守卫读缺席的 config 的字段, 那个插件加载失败, v 缺席; 要紧的只是它不是 unstratified
  assert.deepStrictEqual(others.map(kind), ["one", "absent", "absent", "absent", "absent", "absent"]);
});

// 提到公开名的私有条件 (edsl/PROTOTYPE.md 10.52): 报出的私有名随别的插件往那个公开名登记而变, 只提私有名的不报
const gp = fs.readFileSync(process.argv[3], "utf8").split("\n").filter((l) => l.startsWith("guard-public "));
check("guard-public 只报 r (in peek), 它在 exa 缺席时随之缺席; s (in peek) 只提私有名, 不报", () => {
  assert.deepStrictEqual(gp, ["guard-public tools: r (in peek) has exa"]);
  const m2 = new Manager();
  for (const [k, p] of Object.entries(P)) if (k !== "exa") m2.install(p);
  m2.settle();
  const kind2 = (n) => { const { name, ...o } = nodeOf(n); return m2.resolve("tools", name, o).kind; };
  assert.deepStrictEqual([kind("r (in peek)"), kind2("r (in peek)")], ["one", "absent"]);
  assert.deepStrictEqual([kind("s (in peek)"), kind2("s (in peek)")], ["one", "absent"]);
});

console.log(`${checks} checks passed`);
