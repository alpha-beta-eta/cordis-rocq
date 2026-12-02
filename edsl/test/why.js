"use strict";
// 用法: node test/why.js
// 诊断 why / explain (theories/Structured.v 的 blame_chain): 落定之后, 每个停在 Inactive 而没有失败的 fiber 都有一条
// 原因链, 链的末端是没有提供者的键、失败的提供者, 或键卫生下的并列; 中间是同样停着的提供者。
// 另外检查链是完整的: 对随机的插件表, 落定之后每个停着的 fiber 都得到 blocked, 且每条链都终止于这几种末端之一。

const assert = require("assert");
const { I, Manager } = require("../runtime/rt.js");

// 手写的插件: 声明 + 生成器程序
const plug = (name, { inject = [], local = [], optional = [], provide = [], exports, body } = {}) => ({
  name, inject, local, optional, provide, ...(exports ? { exports } : {}),
  body: body ?? function* () { for (const k of provide) yield I.provide(k, { kind: name }); },
});

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

// 末端: 每条链最终落在这些原因上
function leaves(n, out = []) {
  if (n.status === "failed" || n.status === "disposed") out.push(n.status);
  for (const r of n.reasons ?? []) {
    if (r.kind === "providers") for (const p of r.providers) leaves(p, out);
    else if (r.kind === "parent") leaves(r.parent, out);
    else out.push(r.kind);
  }
  return out;
}

check("没有提供者: C 依赖 k2, B 提供 k2 但依赖没人提供的 k0", () => {
  const m = new Manager();
  m.install(plug("B", { inject: ["k0"], provide: ["k2"] }));
  const c = m.install(plug("C", { inject: ["k2"] }));
  m.settle();
  const w = m.why(c);
  assert.strictEqual(w.status, "blocked");
  assert.strictEqual(w.reasons[0].kind, "providers");
  assert.strictEqual(w.reasons[0].providers[0].name, "B");
  assert.deepStrictEqual(leaves(w), ["missing"]);
  assert.strictEqual(m.explain(c), [
    "C is not running",
    "  needs k2, provided by:",
    "    B is not running",
    "      needs k0: no fiber provides it",
  ].join("\n"));
});

check("提供者失败: 原因链停在失败的提供者上, 带失败的种类与原因", () => {
  const m = new Manager();
  m.install(plug("A", { provide: ["k1"], body: function* () { yield I.fail("no config"); } }));
  const b = m.install(plug("B", { inject: ["k1"] }));
  m.settle();
  const w = m.why(b);
  assert.deepStrictEqual(leaves(w), ["failed"]);
  const a = w.reasons[0].providers[0];
  assert.deepStrictEqual(a.failure, { kind: "program", why: "no config" });
  assert.match(m.explain(b), /A failed \(program: no config\)/);
});

check("运行中的与可以开始的不算停着", () => {
  const m = new Manager();
  const a = m.install(plug("A", { provide: ["k1"] }));
  const b = m.install(plug("B", { inject: ["k1"] }));
  assert.strictEqual(m.why(b).status, "blocked"); // A 还没加载
  m.step(a); // begin
  assert.strictEqual(m.why(a).status, "transient");
  m.settle();
  assert.strictEqual(m.why(a).status, "active");
  assert.strictEqual(m.why(b).status, "active");
  assert.strictEqual(m.explain(b), "B is running");
});

check("被 dispose 的提供者: 原因是提供者已 dispose (落定之前它还在场)", () => {
  const m = new Manager();
  const a = m.install(plug("A", { provide: ["k1"] }));
  const b = m.install(plug("B", { inject: ["k1"] }));
  m.settle();
  m.dispose(a);
  m.step(a); // leave
  assert.strictEqual(m.why(a).status, "transient"); // A 正在卸载
  assert.strictEqual(m.why(b).status, "active");    // B 还没走到它的 leave
  m.settle();
  assert.deepStrictEqual(leaves(m.why(b)), ["missing"]); // A 已移除: 没有提供者
});

check("键卫生: 最高优先级并列时谁都不选, 原因列出并列的各方", () => {
  const m = new Manager();
  m.install(plug("X", { provide: ["tools"], exports: { tools: 1 } }));
  m.install(plug("Y", { provide: ["tools"], exports: { tools: 1 } }));
  const u = m.install(plug("U", { inject: ["tools"] }));
  m.settle();
  const w = m.why(u);
  assert.strictEqual(w.reasons[0].kind, "tie");
  assert.deepStrictEqual(w.reasons[0].candidates.sort(), ["X", "Y"]);
  assert.match(m.explain(u), /needs tools: X, Y tie at priority 1, so none is chosen|needs tools: Y, X tie at priority 1, so none is chosen/);
});

check("键卫生: 私有依赖没有祖先提供", () => {
  const m = new Manager();
  const o = m.install(plug("orphan", { local: ["secret"] }));
  m.settle();
  const w = m.why(o);
  assert.deepStrictEqual(w.reasons, [{ kind: "missing", key: "secret", local: true }]);
  assert.match(m.explain(o), /needs private secret: no fiber provides it/);
});

check("完整性: 随机插件表落定之后, 每个停着的 fiber 都有原因链, 末端只有几种", () => {
  const ENDS = new Set(["missing", "failed", "disposed", "tie", "stale", "undeclared"]);
  for (let seed = 1; seed <= 300; seed++) {
    let s = seed;
    const rnd = () => ((s = (s * 1103515245 + 12345) % 2147483648) / 2147483648);
    const n = 3 + Math.floor(rnd() * 4);
    const m = new Manager();
    const ids = [];
    // 秩: 第 i 个插件只依赖编号更小的插件提供的键, 另有一个没人提供的键 ghost
    for (let i = 0; i < n; i++) {
      const inject = [];
      for (let j = 0; j < i; j++) if (rnd() < 0.4) inject.push(`k${j}`);
      if (rnd() < 0.15) inject.push("ghost");
      const failing = rnd() < 0.15;
      ids.push(m.install(plug(`P${i}`, {
        inject, provide: [`k${i}`],
        body: failing ? function* () { yield I.fail(`P${i} gave up`); } : undefined,
      })));
    }
    m.settle({ seed });
    for (const id of ids) {
      const w = m.why(id);
      assert.ok(["active", "failed", "blocked"].includes(w.status), `seed ${seed}: ${w.status}`);
      if (w.status === "blocked") {
        const ls = leaves(w);
        assert.ok(ls.length > 0 && ls.every((x) => ENDS.has(x)), `seed ${seed}: ${ls}`);
        assert.ok(m.explain(id).split("\n").length >= 2);
      }
    }
  }
});

console.log(`why: ${checks} checks passed`);
