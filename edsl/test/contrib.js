"use strict";
// 用法: node test/contrib.js out/racket/examples.js
// 贡献键 (docs/extensions/CONTRIB.md, edsl/PROTOTYPE.md 10.19) 在 runtime/rt.js 上: 标记由运行时填 (贡献者的作用域), 私有名按标记隔离,
// 公开名按优先级解析、冲突是值, 链按全序排好; 推导只取决于存活贡献的多重集, 与安装次序、调度无关.

const path = require("path");
const assert = require("assert");
const { Manager, I } = require("../runtime/rt.js");

const P = require(path.resolve(process.argv[2]));

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }
const prog = (name, fields, body) =>
  ({ name, inject: [], local: [], optional: [], provide: [], exports: {}, ...fields, body });
const tags = (xs) => xs.map((x) => x.tag);
const contributor = (name, values) =>
  prog(name, { inject: ["tools"] }, function* () { for (const v of values) yield I.put("tools", v); });

check("公开名按优先级解析: shell-plus (5) 胜过 shell (0); 链按优先级排, 高者在前", () => {
  const m = new Manager();
  for (const p of [P.tools_host, P.shell, P.shell_plus]) m.install(p);
  m.settle();
  const r = m.resolve("tools", "ls", { public: true });
  assert.strictEqual(r.kind, "one");
  assert.strictEqual(r.tag, "shell-plus");
  assert.deepStrictEqual(tags(m.chain("tools", "ls", { public: true })), ["shell-plus", "shell"]);
  assert.strictEqual(m.resolve("tools", "nothing", { public: true }).kind, "absent");
});

check("推导与次序无关 (resolve_perm、chain_perm): 各种安装次序、随机调度下解析与链都相同", () => {
  const ps = [P.tools_host, P.shell, P.shell_plus, P.alias, P.pet];
  const results = new Set();
  for (let seed = 0; seed < 60; seed++) {
    const m = new Manager();
    const order = [...ps].sort((a, b) => ((seed * 7 + a.name.length * 13) % 5) - ((seed * 3 + b.name.length * 11) % 5));
    for (const p of order) { m.install(p); m.settle({ seed }); }
    const names = ["ls", "cat", "dir", "pet", "pet-help"];
    results.add(JSON.stringify(names.map((n) => [m.resolve("tools", n, { public: true }), tags(m.chain("tools", n, { public: true }))]),
      (_, x) => (typeof x === "function" ? "<fn>" : x)));
  }
  assert.strictEqual(results.size, 1);
});

check("公开名冲突是值, 不是失败: 两个插件以同一优先级贡献同名, 都 ACTIVE, 解析为 conflict, 各方按标记排好", () => {
  const m = new Manager();
  m.install(P.tools_host);
  const b = m.install(contributor("b", [{ name: "dup", public: true, prio: 2 }]));
  const a = m.install(contributor("a", [{ name: "dup", public: true, prio: 2 }]));
  m.settle();
  assert.strictEqual(m.fibers.get(a).phase, "active");
  assert.strictEqual(m.fibers.get(b).phase, "active");
  const r = m.resolve("tools", "dup", { public: true });
  assert.strictEqual(r.kind, "conflict");
  assert.deepStrictEqual(tags(r.parties), ["a", "b"]);
  m.dispose(b);
  m.settle();
  assert.deepStrictEqual(m.resolve("tools", "dup", { public: true }).tag, "a");
});

check("私有名按标记隔离 (resolve_private_local): 两个插件都用私有名 state, 各读各的; 别的标记读不到", () => {
  const m = new Manager();
  m.install(P.tools_host);
  m.install(contributor("a", [{ name: "state", v: "a" }]));
  m.install(contributor("b", [{ name: "state", v: "b", prio: 9 }]));
  m.settle();
  assert.strictEqual(m.resolve("tools", "state", { tag: "a" }).value.v, "a");
  assert.strictEqual(m.resolve("tools", "state", { tag: "b" }).value.v, "b");
  assert.strictEqual(m.resolve("tools", "state", { tag: "c" }).kind, "absent");
  assert.strictEqual(m.resolve("tools", "state", { public: true }).kind, "absent"); // 公开的 state 是另一个名字
});

check("标记是作用域: 同一个程序的两个实例标记不同, 私有名互不相干; 子 fiber 的贡献带子 fiber 的作用域", () => {
  const m = new Manager();
  m.install(P.tools_host);
  const c = contributor("c", [{ name: "state", v: 1 }]);
  m.install(c, { instance: "c1" });
  m.install(c, { instance: "c2" });
  m.install(P.pet);
  m.settle();
  assert.strictEqual(m.resolve("tools", "state", { tag: "c1" }).tag, "c1");
  assert.strictEqual(m.resolve("tools", "state", { tag: "c2" }).tag, "c2");
  assert.strictEqual(m.resolve("tools", "pet-help", { public: true }).tag, "pet/0");
});

check("同一标记的同一份贡献去重 (Contrib.top 的 nodup): 贡献两次不是冲突; 链里仍有两份", () => {
  const m = new Manager();
  m.install(P.tools_host);
  m.install(contributor("twice", [{ name: "x", public: true }, { name: "x", public: true }]));
  m.settle();
  assert.strictEqual(m.resolve("tools", "x", { public: true }).kind, "one");
  assert.strictEqual(m.chain("tools", "x", { public: true }).length, 2);
});

check("撤回: 胜出者卸载后解析落到下一个; 贡献随 fiber 存亡 (parameter 式的绑定)", () => {
  const m = new Manager();
  m.install(P.tools_host);
  m.install(P.shell);
  const plus = m.install(P.shell_plus);
  m.settle();
  m.dispose(plus);
  m.settle();
  assert.strictEqual(m.resolve("tools", "ls", { public: true }).tag, "shell");
  assert.deepStrictEqual(tags(m.chain("tools", "ls", { public: true })), ["shell"]);
});

check("标记不可伪造 (H3)、字段类型: 带 tag 的贡献、prio 不是非负整数的贡献即被拒, 加载失败", () => {
  for (const [v, re] of [
    [{ name: "ls", tag: "tools-host" }, /cannot carry a tag/],
    [{ name: "ls", prio: -1 }, /prio must be a non-negative integer/],
    [{ name: 3 }, /name must be a string/],
    [{ name: "ls", public: "yes" }, /public must be a boolean/],
    [{ name: "ls", when: { has: "a", not: "b" } }, /guard must be/],
    [{ name: "ls", when: 3 }, /guard must be/],
  ]) {
    const m = new Manager();
    m.install(P.tools_host);
    const f = m.install(contributor("bad", [v]));
    m.settle();
    assert.match(String(m.fibers.get(f).error), re);
    assert.deepStrictEqual(m.contributions("tools"), []);
  }
});

// 带守卫的贡献 (ContribGuard.v, edsl/PROTOTYPE.md 10.33): 表是 resolve ∘ effective
const kinds = (m, ns) => ns.map((n) => { const r = m.resolve("tools", n, { public: true }); return r.kind === "one" ? r.tag : r.kind; });

check("正条件: alias 的 dir 只在公开的 ls 生效时生效; shell 卸载, dir 随之失效; 次序无关", () => {
  const m = new Manager();
  m.install(P.tools_host);
  const a = m.install(P.alias);
  m.settle();
  assert.deepStrictEqual(kinds(m, ["dir"]), ["absent"]);
  assert.deepStrictEqual(m.chain("tools", "dir", { public: true }), []);
  const sh = m.install(P.shell);
  m.settle();
  assert.deepStrictEqual(kinds(m, ["dir", "ls"]), ["alias", "shell"]);
  m.dispose(sh);
  m.settle();
  assert.deepStrictEqual(kinds(m, ["dir"]), ["absent"]);
  assert.ok(m.fibers.get(a).phase === "active");
});

check("正条件的链: a 要 b, b 要 c; c 一出现三个都生效 (最小不动点), 互相要求的 x、y 都不生效", () => {
  const m = new Manager();
  m.install(P.tools_host);
  m.install(contributor("p", [
    { name: "a", public: true, when: "b" }, { name: "b", public: true, when: { all: ["c", true] } },
    { name: "x", public: true, when: "y" }, { name: "y", public: true, when: { any: ["x", "nothing"] } }]));
  m.settle();
  assert.deepStrictEqual(kinds(m, ["a", "b", "x", "y"]), ["absent", "absent", "absent", "absent"]);
  m.install(contributor("q", [{ name: "c", public: true }]));
  m.settle();
  assert.deepStrictEqual(kinds(m, ["a", "b", "c", "x", "y"]), ["p", "p", "q", "absent", "absent"]);
});

check("分层的否定: exa 不在时 ls 用 plain; exa 出现后 plain 失效, 由 colored 接替 (同名不同值, 不冲突)", () => {
  const m = new Manager();
  m.install(P.tools_host);
  m.install(contributor("ls", [
    { name: "ls", public: true, v: "plain", when: { not: "exa" } },
    { name: "ls", public: true, v: "colored", when: "exa" }]));
  m.settle();
  assert.strictEqual(m.resolve("tools", "ls", { public: true }).value.v, "plain");
  const x = m.install(contributor("exa", [{ name: "exa", public: true }]));
  m.settle();
  assert.strictEqual(m.resolve("tools", "ls", { public: true }).value.v, "colored");
  m.dispose(x);
  m.settle();
  assert.strictEqual(m.resolve("tools", "ls", { public: true }).value.v, "plain");
});

check("经过否定的环是值, 不是失败: a 要没有 b, b 要没有 a, 两者都 unstratified, 依赖它们的 c 也是; 别的名字照常", () => {
  const m = new Manager();
  m.install(P.tools_host);
  const p = m.install(contributor("p", [{ name: "a", public: true, when: { not: "b" } }, { name: "ok", public: true }]));
  const q = m.install(contributor("q", [{ name: "b", public: true, when: { not: "a" } }, { name: "c", public: true, when: "a" }]));
  m.settle();
  assert.deepStrictEqual(kinds(m, ["a", "b", "c", "ok"]), ["unstratified", "unstratified", "unstratified", "p"]);
  assert.deepStrictEqual(tags(m.resolve("tools", "a", { public: true }).parties), ["p"]);
  assert.ok(m.fibers.get(p).phase === "active" && m.fibers.get(q).phase === "active");
  m.dispose(q);
  m.settle();
  assert.deepStrictEqual(kinds(m, ["a", "b", "c"]), ["p", "absent", "absent"]);
});

check("私有名的守卫看本标记: c1 的私有 on 只让 c1 的 feature 生效", () => {
  const m = new Manager();
  m.install(P.tools_host);
  const c = (on) => contributor("c", [...(on ? [{ name: "on" }] : []), { name: "feature", when: { has: "on", public: false } }]);
  m.install(c(true), { instance: "c1" });
  m.install(c(false), { instance: "c2" });
  m.settle();
  assert.strictEqual(m.resolve("tools", "feature", { tag: "c1" }).kind, "one");
  assert.strictEqual(m.resolve("tools", "feature", { tag: "c2" }).kind, "absent");
});

check("带守卫的推导与次序无关: 各种安装次序、随机调度", () => {
  const ps = [P.tools_host, P.shell, P.alias,
    contributor("n", [{ name: "ls", public: true, prio: 1, v: "n", when: { not: "dir" } }, { name: "z", public: true, when: { not: "z2" } }]),
    contributor("z", [{ name: "z2", public: true, when: { all: ["ls", { not: "cat" }] } }])];
  const results = new Set();
  for (let seed = 0; seed < 60; seed++) {
    const m = new Manager();
    const order = [...ps].sort((a, b) => ((seed * 7 + a.name.length * 13) % 5) - ((seed * 3 + b.name.length * 11) % 5));
    for (const p of order) { m.install(p); m.settle({ seed }); }
    results.add(JSON.stringify(["ls", "dir", "z", "z2"].map((n) => [m.resolve("tools", n, { public: true }), tags(m.chain("tools", n, { public: true }))]),
      (_, x) => (typeof x === "function" ? "<fn>" : x)));
  }
  assert.strictEqual(results.size, 1);
});

console.log(`${checks} checks passed`);
