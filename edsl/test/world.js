"use strict";
// 用法: node test/world.js out/racket/examples.js
// 外部世界里的读文件与读设置 (runtime/world.js, edsl/PROTOTYPE.md 10.57) 在 runtime/rt.js 上: 世界由 world.answer 拼成, settings 是桩.
// 程序多是手写的 (请求是数据). 持续的外部读取 observe (10.58): 生成的 lister 插件, 世界带 watch.

const fs = require("fs");
const os = require("os");
const path = require("path");
const assert = require("assert");
const { Manager, I } = require("../runtime/rt.js");
const world = require("../runtime/world.js");

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

const dir = fs.mkdtempSync(path.join(os.tmpdir(), "edsl-world-"));
const file = (n, s) => { const p = path.join(dir, n); fs.writeFileSync(p, s); return p; };

// settings 的桩: describe 按 redactSecrets 交出各条目的值 (密钥换成占位)
const rows = { greeter: { mode: "loud", token: "s3cret", nested: { level: 2 } } };
const settings = {
  describe({ redactSecrets } = {}) {
    return Object.entries(rows).map(([ns, value]) => ({ ns, value: redactSecrets ? { ...value, token: "<redacted>" } : value }));
  },
};
const asked = [];
const m = new Manager({ world: (name, req) => { asked.push(req.kind); return world.answer(req, { settings }); } });

// 读一次, 把回答记进 tools 的贡献里 (程序只能把回答交给对象语言; 这里直接 put 出去好观察)
const reader = (name, req) => ({ name, inject: ["tools"], optional: [], provide: [],
  *body() { const v = yield I.ext(req); yield I.put("tools", { name, v }); } });
const seen = (name) => m.contributions("tools").find((c) => c.name === name)?.v;
const host = { name: "tools-host", inject: [], optional: [], provide: ["tools"], *body() { yield I.provide("tools", {}); } };
m.install(host);

check("file: 文本与 JSON; ~/ 相对主目录; 回答深冻结", () => {
  const t = file("a.txt", "hello");
  const j = file("b.json", '{"x":[1,2]}');
  const a = m.install(reader("text", { kind: "file", path: t }));
  const b = m.install(reader("json", { kind: "file", path: j, as: "json" }));
  m.settle();
  assert.strictEqual(seen("text"), "hello");
  assert.deepStrictEqual(seen("json"), { x: [1, 2] });
  assert.ok(Object.isFrozen(seen("json").x));
  const home = path.join(os.homedir(), `.edsl-world-test-${process.pid}`);
  fs.writeFileSync(home, "from home");
  try {
    const c = m.install(reader("home", { kind: "file", path: `~/.edsl-world-test-${process.pid}` }));
    m.settle();
    assert.strictEqual(seen("home"), "from home");
    m.dispose(c);
  } finally { fs.rmSync(home); }
  m.dispose(a); m.dispose(b);
  m.settle();
});

check("file: 不存在答 null (确定的回答); 相对路径、太大、不是 JSON、目录都拒绝 (种类 external)", () => {
  const a = m.install(reader("missing", { kind: "file", path: path.join(dir, "nope.txt") }));
  m.settle();
  assert.strictEqual(seen("missing"), null);
  m.dispose(a);
  const big = file("big.txt", "x".repeat(world.FILE_MAX + 1));
  const bad = [
    [{ kind: "file", path: "relative.txt" }, /absolute or start with ~\//],
    [{ kind: "file", path: big }, /larger than/],
    [{ kind: "file", path: file("c.json", "{"), as: "json" }, /not JSON/],
    [{ kind: "file", path: dir }, /not a regular file/],
    [{ kind: "file", path: big, as: "yaml" }, /as must be/],
    [{ kind: "file", path: big, encoding: "latin1" }, /unknown field encoding/],
  ];
  for (const [req, re] of bad) {
    const id = m.install(reader("bad", req));
    m.settle();
    assert.strictEqual(m.failure(id).kind, "external");
    assert.match(m.failure(id).why, re);
    m.dispose(id);
    m.settle();
  }
});

check("setting: 条目的值经脱敏的 describe; field 取一项; 条目或字段不在答 null", () => {
  const ids = [
    m.install(reader("whole", { kind: "setting", ns: "greeter" })),
    m.install(reader("mode", { kind: "setting", ns: "greeter", field: "mode" })),
    m.install(reader("deep", { kind: "setting", ns: "greeter", field: "nested.level" })),
    m.install(reader("absent", { kind: "setting", ns: "nobody" })),
    m.install(reader("nofield", { kind: "setting", ns: "greeter", field: "mode.x" })),
  ];
  m.settle();
  assert.deepStrictEqual(seen("whole"), { mode: "loud", token: "<redacted>", nested: { level: 2 } });
  assert.strictEqual(seen("mode"), "loud");
  assert.strictEqual(seen("deep"), 2);
  assert.strictEqual(seen("absent"), null);
  assert.strictEqual(seen("nofield"), null);
  for (const id of ids) m.dispose(id);
  m.settle();
});

check("setting 改了: reconfigure 只重载回答变了的组件; 没有 settings 服务即拒绝", () => {
  const a = m.install(reader("mode2", { kind: "setting", ns: "greeter", field: "mode" }));
  const b = m.install(reader("lvl", { kind: "setting", ns: "greeter", field: "nested.level" }));
  m.settle();
  rows.greeter = { ...rows.greeter, mode: "quiet" };
  assert.deepStrictEqual(m.reconfigure(["mode2", "lvl"]), ["mode2"]);
  m.settle();
  assert.strictEqual(seen("mode2"), "quiet");
  assert.strictEqual(seen("lvl"), 2);
  m.dispose(a); m.dispose(b);
  m.settle();
  const bare = new Manager({ world: (_, req) => world.answer(req) });
  bare.install(host);
  const id = bare.install(reader("x", { kind: "setting", ns: "greeter" }));
  bare.settle();
  assert.match(bare.failure(id).why, /no settings service/);
});

check("不认识的 kind 交回 undefined (拒绝)", () => {
  assert.strictEqual(world.answer({ kind: "clock" }), undefined);
  assert.strictEqual(world.answer(null), undefined);
});

// ---------------------------------------------------------------- observe (10.58)
const P = require(path.resolve(process.argv[2]));
// 带 watch 的世界: 工具表是外部状态, 改了就通知订阅者
const table = ["mcp__a", "other"];
const subs = new Set();
const live = (_, req) => req.kind === "tools" ? table.filter((n) => n.startsWith(req.prefix ?? "")).sort() : world.answer(req, { settings });
live.subscribe = (_, req, notify) => { if (req.kind !== "tools") return undefined; subs.add(notify); return () => subs.delete(notify); };
const change = (f) => { f(table); for (const n of [...subs]) n(); };

check("observe: 回答变了即重载 (只这个组件), 变了的回答交给载荷; 没变的通知不重载", () => {
  const w = new Manager({ world: live });
  w.install(P.tools_host);
  const id = w.install(P.lister);
  w.settle();
  const exec = () => w.contributions("tools").find((c) => c.name === "lister").exec("x");
  assert.strictEqual(exec(), "mcp__a x");
  assert.strictEqual(subs.size, 1);
  change((t) => t.push("other2"));           // 前缀之外: 回答没变
  w.settle();
  assert.deepStrictEqual(w.observed, []);
  change((t) => t.push("mcp__b"));
  assert.deepStrictEqual(w.observed, ["lister"]);
  w.settle();
  assert.strictEqual(exec(), "mcp__a,mcp__b x");
  assert.strictEqual(subs.size, 1, "旧的订阅随回答被忘掉而取消, 重载时订阅新的");
  w.dispose(id);
  w.settle();
  w.forgetWorld("lister");
  assert.strictEqual(subs.size, 0);
});

check("ext 读同一个请求不订阅, 不随世界变化重载; 世界没有 watch 时 observe 与 ext 相同", () => {
  const w = new Manager({ world: live });
  w.install(host);
  w.install(reader("once", { kind: "tools" }));
  w.settle();
  assert.strictEqual(subs.size, 0);
  const plain = new Manager({ world: (_, req) => req.kind === "tools" ? [...table] : undefined });
  plain.install(host);
  const id = plain.install({ name: "o", inject: ["tools"], optional: [], provide: [],
    *body() { const v = yield I.observe({ kind: "tools" }); yield I.put("tools", { name: "o", v }); } });
  plain.settle();
  assert.strictEqual(plain.fibers.get(id).phase, "active");
});

// 资源作来源 (edsl/PROTOTYPE.md 10.61): { kind: "source", of: 句柄, key? } 由资源模块的 read/watch 作答, 不经世界
const counter = {
  acquire(start) { return { n: start, subs: new Set(), released: false }; },
  release(r) { r.released = true; },
  read(r, key) { return key === "double" ? r.n * 2 : r.n; },
  subscribe(r, _key, notify) { r.subs.add(notify); return () => r.subs.delete(notify); },
};
const bump = (r) => { r.n++; for (const f of [...r.subs]) f(); };
let held = null, loads = 0;
const sourced = (name, key) => ({ name, inject: ["tools"], optional: [], provide: [],
  *body() {
    loads++;
    const h = yield I.resource(counter, [10]);
    const v = yield I.observe(key === undefined ? { kind: "source", of: h } : { kind: "source", of: h, key });
    yield I.put("tools", { name, v });
  } });

check("source: 回答由资源模块的 read 给出 (没有世界也行); 两次获取是两个来源, 请求不撞", () => {
  const s = new Manager({});
  s.install(host);
  s.install(sourced("c1"));
  s.install(sourced("c2", "double"));
  s.settle();
  const got = (n) => s.contributions("tools").find((c) => c.name === n)?.v;
  assert.deepStrictEqual([got("c1"), got("c2")], [10, 20]);
});

check("source 的 observe: 资源通知后重新问, 回答变了重载 (重新获取资源, 读新的); 卸载后订阅随资源释放", () => {
  const mod = { ...counter, acquire(start) { held = counter.acquire(start + (loads > 1 ? 5 : 0)); return held; } };
  loads = 0;
  const s = new Manager({});
  s.install(host);
  const id = s.install({ name: "w", inject: ["tools"], optional: [], provide: [],
    *body() { loads++; const h = yield I.resource(mod, [1]); const v = yield I.observe({ kind: "source", of: h }); yield I.put("tools", { name: "w", v }); } });
  s.settle();
  const got = () => s.contributions("tools").find((c) => c.name === "w")?.v;
  assert.strictEqual(got(), 1);
  const first = held;
  bump(first);
  s.settle();
  assert.strictEqual(loads, 2);
  assert.ok(first.released);
  assert.strictEqual(got(), 6);
  assert.strictEqual(first.subs.size, 0, "the old subscription was not dropped");
  s.dispose(id);
  s.settle();
  assert.ok(held.released);
  assert.strictEqual(held.subs.size, 0);
});

check("source 的请求要求句柄来自有 read 的资源模块: 普通值、原语、没有 read 的模块都失败 (种类 program)", () => {
  const s = new Manager({});
  const bad = (name, mk) => s.install({ name, inject: [], optional: [], provide: [],
    *body() { const of = yield* mk(); yield I.ext({ kind: "source", of }); } });
  const ids = [
    bad("plain", function* () { return {}; }),
    bad("noread", function* () { return yield I.resource({ acquire: () => ({}), release() {} }, []); }),
    bad("extra", function* () { const h = yield I.resource(counter, [0]); return { h }; }),
  ];
  s.settle();
  for (const id of ids) assert.strictEqual(s.failure(id)?.kind, "program", String(id));
});

fs.rmSync(dir, { recursive: true });
console.log(`${checks} checks passed`);
