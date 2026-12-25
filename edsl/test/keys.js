"use strict";
// 用法: node test/keys.js out/racket/examples.js
// 键卫生 (keys/, edsl/PROTOTYPE.md 10.18) 在 runtime/rt.js 上: 私有名按实例区分、私有依赖沿父链解析、导出名按优先级
// 选 (并列是值不是失败)、子 fiber 继承父 fiber 的选择、实例 id, 以及给对拍用的 keys: "core" 模式保持原来的语义.

const path = require("path");
const assert = require("assert");
const { Manager, I } = require("../runtime/rt.js");

const P = require(path.resolve(process.argv[2]));

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }
const phase = (m, id) => m.fibers.get(id)?.phase ?? "gone";
const childOf = (m, id) => [...m.fibers.values()].find((f) => f.parent === id);
const prog = (name, fields, body = function* () {}) =>
  ({ name, inject: [], local: [], optional: [], provide: [], exports: {}, ...fields, body });

check("私有名按实例区分 (K1、K3): 两个 vault 实例各有各的 secret, 各自的 reader 只往自己的 secret 里写", () => {
  const m = new Manager();
  const v1 = m.install(P.vault, { instance: "v1" });
  const v2 = m.install(P.vault, { instance: "v2" });
  m.settle();
  for (const v of [v1, v2]) {
    assert.strictEqual(phase(m, v), "active");
    assert.strictEqual(phase(m, childOf(m, v).id), "active");
  }
  assert.deepStrictEqual(m.contributions("v1::secret"), [{ reader: "vault" }]);
  assert.deepStrictEqual(m.contributions("v2::secret"), [{ reader: "vault" }]);
  assert.deepStrictEqual([...m.bindings.keys()].sort(), ["v1::secret", "v2::secret"]);
});

check("实例 id: 同一实例在旧 fiber 移除之前再装即拒绝; 移除之后可以再装", () => {
  const m = new Manager();
  const v = m.install(P.vault, { instance: "v1" });
  m.settle();
  assert.throws(() => m.install(P.vault, { instance: "v1" }), /instance v1 is taken/);
  m.dispose(v);
  m.settle();
  m.install(P.vault, { instance: "v1" });
  m.settle();
});

check("私有依赖只能由祖先满足 (K2、K5): vault-reader 单独装上时 target 为 ⊥, 一直不加载; 别的插件的私有名也看不见", () => {
  const m = new Manager();
  m.install(P.vault, { instance: "v1" });
  const r = m.install(P.vault_reader);
  m.settle();
  assert.strictEqual(phase(m, r), "inactive");
  assert.strictEqual(m.target(m.fibers.get(r)), null);
});

check("最近的祖先遮蔽更远的: 孙 fiber 的私有依赖解析到父 fiber, 不到祖父", () => {
  const m = new Manager();
  const grand = prog("grand", { local: ["x"] }, function* () { const v = yield I.read("x"); yield I.put("x", { saw: v.who }); });
  const mid = prog("mid", { provide: ["x"] }, function* () { yield I.provide("x", { who: "mid" }); yield I.spawn(grand); });
  const top = prog("top", { provide: ["x"] }, function* () { yield I.provide("x", { who: "top" }); yield I.spawn(mid); });
  m.install(top);
  m.settle();
  assert.deepStrictEqual(m.contributions("top/0::x"), [{ saw: "mid" }]);
  assert.deepStrictEqual(m.contributions("top::x"), []);
});

check("私有依赖是真依赖 (差异 e): 父 fiber 卸载时等子 fiber 退出, 才撤销私有服务", () => {
  const m = new Manager();
  const v = m.install(P.vault, { instance: "v1" });
  m.settle();
  const r = childOf(m, v).id;
  m.dispose(v);
  m.log.length = 0;
  m.settle();
  const at = (re) => m.log.findIndex((l) => re.test(l));
  const readerGone = at(new RegExp(`^#${r} remove`));
  const secretUndone = at(new RegExp(`^#${v} undo provide`));
  assert.ok(readerGone >= 0 && secretUndone > readerGone, m.log.join("\n"));
});

check("导出名按优先级选 (K4): tools-mirror (优先级 1) 出现后依赖者改绑到它; 它离开后改回 tools-host", () => {
  const m = new Manager();
  m.install(P.tools_host);
  const sh = m.install(P.shell);
  m.settle();
  assert.deepStrictEqual(m.contributions("tools-host::tools").map((c) => c.name), ["ls", "cat"]);
  const mir = m.install(P.tools_mirror);
  m.settle();
  assert.deepStrictEqual(m.contributions("tools-host::tools"), []);
  assert.deepStrictEqual(m.contributions("tools-mirror::tools").map((c) => c.name), ["ls", "cat"]);
  assert.strictEqual(phase(m, sh), "active");
  m.dispose(mir);
  m.settle();
  assert.deepStrictEqual(m.contributions("tools-host::tools").map((c) => c.name), ["ls", "cat"]);
});

check("导出名并列是值, 不是失败 (K4): 两个同优先级的导出者都能装上, 依赖者等待, conflicts() 报告; 一方离开即解析", () => {
  const m = new Manager();
  const other = prog("tools-other", { provide: ["tools"], exports: { tools: 0 } }, function* () { yield I.provide("tools", { kind: "other" }); });
  m.install(P.tools_host);
  const o = m.install(other);
  const sh = m.install(P.shell);
  m.settle();
  assert.strictEqual(phase(m, o), "active");
  assert.strictEqual(phase(m, sh), "inactive");
  assert.strictEqual(m.fibers.get(sh).error, null);
  assert.deepStrictEqual(m.conflicts(), ["tools"]);
  m.dispose(o);
  m.settle();
  assert.strictEqual(phase(m, sh), "active");
  assert.deepStrictEqual(m.conflicts(), []);
});

check("子 fiber 继承父 fiber 的选择 (kSub): 更好的导出者出现时父 fiber 重新加载, 子树随之重来, 子 fiber 跟着父 fiber 改绑", () => {
  const m = new Manager();
  m.install(P.tools_host);
  const pet = m.install(P.pet);
  m.settle();
  const helper = () => childOf(m, pet);
  assert.strictEqual(phase(m, helper().id), "active");
  assert.ok(m.contributions("tools-host::tools").some((c) => c.name === "pet-help"));
  m.install(P.tools_mirror);
  m.settle();
  assert.ok(m.contributions("tools-mirror::tools").some((c) => c.name === "pet-help"));
  assert.ok(!m.contributions("tools-host::tools").some((c) => c.name === "pet-help"));
  assert.strictEqual(phase(m, helper().id), "active");
});

check("子 fiber 继承来的选择要新鲜 (Scoped.fresh): 更好的导出者一出现, 子 fiber 的 target 就是 ⊥, 不等父 fiber 先重来", () => {
  const m = new Manager();
  m.install(P.tools_host);
  const pet = m.install(P.pet);
  m.settle();
  const helper = childOf(m, pet);
  assert.notStrictEqual(m.target(helper), null);
  const mir = m.install(P.tools_mirror);
  for (let i = 0; i < 3 && phase(m, mir) !== "active"; i++) m.step(mir); // 只让 mirror 走到 Active
  assert.strictEqual(phase(m, mir), "active");
  assert.strictEqual(phase(m, pet), "active"); // 父 fiber 还没离开
  assert.strictEqual(m.target(helper), null);  // 子 fiber 已经过时 (与 keys/Scoped.v 逐步对拍查出的那一处)
});

check("父插件没有声明子插件的导出依赖: 子 fiber 继承不到选择, 一直不加载 (链接期的 kSub 检查拦的就是这个)", () => {
  const m = new Manager();
  const kid = prog("kid", { inject: ["tools"] }, function* () { yield I.put("tools", { name: "kid" }); });
  const parent = prog("parent", {}, function* () { yield I.spawn(kid); });
  m.install(P.tools_host);
  const p = m.install(parent);
  m.settle();
  assert.strictEqual(phase(m, childOf(m, p).id), "inactive");
});

check("keys: \"core\" 保持原来的核心语义 (对拍用): 两个插件提供同一个名字即拒绝, 键是全局名字", () => {
  const m = new Manager({ keys: "core" });
  m.install(P.tools_host);
  assert.throws(() => m.install(P.tools_mirror), /都提供 tools/);
  m.settle();
  assert.deepStrictEqual([...m.bindings.keys()], ["tools"]);
});

console.log(`${checks} checks passed`);
