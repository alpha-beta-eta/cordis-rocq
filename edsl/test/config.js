"use strict";
// 用法: node test/config.js
// 运行期会改的配置 (edsl/PROTOTYPE.md 10.35) 在 runtime/rt.js 上: 配置是外部世界的一部分, 每个开关一个组件读它、提供一个键;
// 按开关挂的子插件放在只依赖那个键的包装里. 改一个开关, reconfigure 只重载读了它的组件和依赖它的子树.

const assert = require("assert");
const { I, Manager } = require("../runtime/rt.js");

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

const MODES = ["ptc", "cordis", "minimal"];
// 开关: 读配置的一项, 提供 mode.<m>
const sw = (m) => ({
  name: `mode-${m}`, inject: [], optional: [], provide: [`mode.${m}`], exports: { [`mode.${m}`]: 0 },
  *body() { const on = yield I.ext({ kind: "config", name: m }); yield I.provide(`mode.${m}`, { on }); },
});
// 包装: 只依赖自己的开关, 开着才 spawn consumer; consumer 往 tools 里登记
const consumer = (m) => ({
  name: `ops-${m}-consumer`, inject: ["tools"], optional: [], provide: [], exports: {},
  *body() { yield I.put("tools", { name: `ops_${m}` }); },
});
const wrap = (m) => ({
  name: `ops-${m}`, inject: [`mode.${m}`, "tools"], optional: [], provide: [], exports: {},
  *body() { const s = yield I.read(`mode.${m}`); if (s.on) yield I.spawn(consumer(m)); },
});
const host = {
  name: "tools-host", inject: [], optional: [], provide: ["tools"], exports: { tools: 0 },
  *body() { yield I.provide("tools", {}); },
};

function setup(cfg, seed = null) {
  const m = new Manager({ world: (c, req) => (req.kind === "config" ? cfg[req.name] : undefined) });
  m.install(host);
  for (const x of MODES) { m.install(sw(x)); m.install(wrap(x)); }
  m.settle({ seed });
  return m;
}
const tools = (m) => m.contributions("tools").map((v) => v.name).sort();

check("初始配置: 开着的模式才有工具", () => {
  const m = setup({ ptc: true, cordis: false, minimal: true });
  assert.deepStrictEqual(tools(m), ["ops_minimal", "ops_ptc"]);
});

check("改一个开关: 只重载读它的组件与它的子树; 别的模式的贡献 (token) 不动", () => {
  const cfg = { ptc: true, cordis: false, minimal: true };
  const m = setup(cfg);
  const before = new Map(m.bindings.get([...m.bindings.keys()].find((k) => k.endsWith("::tools"))).C.map((c) => [c.value.name, c.token]));
  cfg.cordis = true;
  assert.deepStrictEqual(m.reconfigure(), ["mode-cordis"]);
  const n = m.log.length;
  m.settle();
  const moved = new Set(m.log.slice(n).map((l) => m.fibers.get(Number(l.slice(1, l.indexOf(" "))))?.plugin.name).filter(Boolean));
  assert.ok([...moved].every((x) => x.includes("cordis")), [...moved].join(","));
  assert.deepStrictEqual(tools(m), ["ops_cordis", "ops_minimal", "ops_ptc"]);
  const after = new Map(m.bindings.get([...m.bindings.keys()].find((k) => k.endsWith("::tools"))).C.map((c) => [c.value.name, c.token]));
  assert.strictEqual(after.get("ops_ptc"), before.get("ops_ptc"));
  assert.strictEqual(after.get("ops_minimal"), before.get("ops_minimal"));
});

check("回答没变: 什么也不重载", () => {
  const cfg = { ptc: true, cordis: false, minimal: true };
  const m = setup(cfg);
  assert.deepStrictEqual(m.reconfigure(), []);
  const n = m.log.length;
  m.settle();
  assert.strictEqual(m.log.length, n);
});

check("关掉: consumer 撤下, 贡献撤销; 原来拒绝的项给出回答后, 失败的开关按新世界重来", () => {
  const cfg = { ptc: true, cordis: false };
  const m = setup(cfg);
  const min = [...m.fibers.values()].find((f) => f.plugin.name === "mode-minimal");
  assert.strictEqual(m.failure(min.id).kind, "external");
  cfg.ptc = false; cfg.minimal = true;
  assert.deepStrictEqual(m.reconfigure(), ["mode-minimal", "mode-ptc"]);
  m.settle();
  assert.deepStrictEqual(tools(m), ["ops_minimal"]);
  assert.strictEqual(m.failure(min.id), null);
});

check("与调度无关: 同一串配置变化, 50 个随机调度下终态相同", () => {
  const snaps = new Set();
  for (let seed = 1; seed <= 50; seed++) {
    const cfg = { ptc: true, cordis: false, minimal: true };
    const m = setup(cfg, seed);
    cfg.ptc = false; cfg.cordis = true; m.reconfigure(); m.settle({ seed });
    cfg.minimal = false; m.reconfigure(["mode-minimal"]); m.settle({ seed });
    snaps.add(JSON.stringify(tools(m)));
  }
  assert.deepStrictEqual([...snaps], [JSON.stringify(["ops_cordis"])]);
});

console.log(`${checks} checks passed`);
