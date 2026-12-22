"use strict";
// 用法: node test/world.js
// 外部世界里的读文件与读设置 (runtime/world.js, edsl/EDSL.md 10.57) 在 runtime/rt.js 上: 世界由 world.answer 拼成, settings 是桩.
// 程序是手写的 (请求是数据, 两个前端照常生成, 不需要新的语言构造).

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

fs.rmSync(dir, { recursive: true });
console.log(`${checks} checks passed`);
