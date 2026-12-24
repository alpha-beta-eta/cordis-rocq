"use strict";
// 用法: node test/loop.js 生成的模块 (out/racket/catch.js 或 out/ocaml/catch.js)
// 有界循环 (edsl/EDSL.md 第 24 节): (loop (x e) #:max n s ...) 对列表的每一项走一遍体. 带 try 的插件是 freer 形式 (按下标递归),
// 不带的是生成器形式 (for ... of). 列表长过上界或不是列表时程序失败 (可被 try 接住).

const assert = require("assert");
const path = require("path");
const { Manager, I, fromFreer } = require("../runtime/rt.js");

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

const P = require(path.resolve(process.argv[2]));
const names = (m) => {
  const out = [];
  for (const [k, b] of m.bindings) if (k.endsWith("::tools")) for (const c of b.C) if (c.value.name) out.push(c.value.name);
  return out.sort();
};
// 另一个导出 config 的插件, 优先级更高: 依赖者换到它
const config2 = (names) => ({ name: "config2", inject: [], local: [], optional: [], provide: ["config"], exports: { config: 1 },
  body: function* () { yield I.provide("config", { enabled: true, prefix: "p", names }); } });

check("形式: lister (带 try) 是 freer, plain-lister 是生成器", () => {
  assert.strictEqual(P.lister.freer, true);
  assert.strictEqual(P.plain_lister.freer, undefined);
});

check("对每个名字登记一个, 再接着往下 (freer 与生成器两种形式)", () => {
  const m = new Manager();
  m.install(P.tools_host); m.install(P.config); m.install(P.lister); m.install(P.plain_lister);
  m.settle();
  assert.deepStrictEqual(names(m), ["cat", "listed", "ls", "plain-done", "plain-x"]);
});

check("名字多于上界: lister 的失败被 try 接住, 改登记 none; plain-lister 整个加载失败", () => {
  const m = new Manager();
  m.install(P.tools_host); m.install(P.config);
  const a = m.install(P.lister), b = m.install(P.plain_lister);
  m.settle();
  m.install(config2(["a", "b", "c", "d", "e"])); m.settle();
  assert.strictEqual(m.fibers.get(a).phase, "active");
  assert.strictEqual(m.fibers.get(b).phase, "inactive");
  assert.match(m.failure(b).why, /loop: not a list of at most 4/);
  assert.deepStrictEqual(names(m), ["listed", "none"]);
});

check("上界之内换了列表: 重新加载, 按新列表登记; 空列表一个也不登记", () => {
  const m = new Manager();
  m.install(P.tools_host); m.install(P.config);
  m.install(P.lister); m.install(P.plain_lister);
  const c = m.install(config2(["x", "cat", "y"])); m.settle();
  assert.deepStrictEqual(names(m), ["cat", "listed", "plain-done", "plain-x", "plain-x", "x", "y"]);
  m.dispose(c); m.settle();
  m.install(config2([])); m.settle();
  assert.deepStrictEqual(names(m), ["listed", "plain-done"]);
});

check("不是列表: 程序失败", () => {
  const m = new Manager();
  m.install(P.tools_host);
  m.install({ ...config2("ls"), name: "c3" });
  const b = m.install(P.plain_lister); m.settle();
  assert.match(m.failure(b).why, /loop: not a list/);
  assert.strictEqual(m.failure(b).kind, "program");
});

check("freer 形式的循环可以从中间续上: 体里的节点是值, 再走一次得到同样的指令", () => {
  const g1 = fromFreer(P.lister.body()), g2 = fromFreer(P.lister.body());
  const run = (g) => { const ops = []; let s = g.next(); s = g.next({ names: ["a", "b"] }); while (!s.done) { ops.push(s.value.op + (s.value.value?.name ? ` ${s.value.value.name}` : "")); s = g.next(); } return ops; };
  assert.deepStrictEqual(run(g1), ["put a", "put b", "put listed"]);
  assert.deepStrictEqual(run(g2), run(fromFreer(P.lister.body())));
});

console.log(`${checks} checks passed`);
