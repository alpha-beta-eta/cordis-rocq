"use strict";
// 用法: node test/ext.js out/racket/examples.js
// 外部读取 (errors/Async.v 的 EExt, edsl/PROTOTYPE.md 10.20) 在 runtime/rt.js 上: 按回答分支, 世界是确定的输入
// (一次运行里同一个请求同一个回答), 拒绝即加载失败且报告为外部失败 (errors/AsyncKind.v), 回答可以是 promise.

const path = require("path");
const assert = require("assert");
const { Manager, I, prim } = require("../runtime/rt.js");
const echo = require("../payload/echo.js");

const P = require(path.resolve(process.argv[2]));

let checks = 0;
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`); }
const greet = (m) => m.resolve("tools", "greet", { public: true });
const prog = (name, body, fields = {}) =>
  ({ name, inject: [], local: [], optional: [], provide: [], exports: {}, ...fields, body });

(async () => {
  await check("按回答分支: 同一个程序, 世界说 loud 时登记 HELLO, 否则 hello; 载荷照旧惰性构造", () => {
    for (const [mode, want] of [["loud", "HELLO x"], ["quiet", "hello x"]]) {
      const m = new Manager({ world: (name, req) => (req.key === "greeting" ? { mode } : undefined) });
      m.install(P.tools_host);
      m.install(P.greeter);
      m.settle();
      const made = echo.made;
      const r = greet(m);
      assert.strictEqual(r.kind, "one");
      assert.strictEqual(echo.made, made);
      assert.strictEqual(r.value.exec("x"), want);
    }
  });

  await check("世界是确定的输入: 同一个请求只问一次, restart 之后仍是同一个回答; forgetWorld 之后再 restart 才重新问", () => {
    let n = 0;
    const m = new Manager({ world: (name, req) => ({ mode: ++n === 1 ? "loud" : "quiet", asked: name }) });
    m.install(P.tools_host);
    const g = m.install(P.greeter);
    m.settle();
    assert.strictEqual(greet(m).value.exec("x"), "HELLO x");
    m.restart(g); m.settle();
    assert.strictEqual(n, 1);
    assert.strictEqual(greet(m).value.exec("x"), "HELLO x");
    m.forgetWorld("greeter");
    m.restart(g); m.settle();
    assert.strictEqual(n, 2);
    assert.strictEqual(greet(m).value.exec("x"), "hello x");
  });

  await check("世界按组件问: 回答里看得到是哪个组件问的; 两个组件问同一个请求各问各的", () => {
    const asked = [];
    const m = new Manager({ world: (name, req) => { asked.push(name); return { who: name }; } });
    const got = {};
    const mk = (name) => prog(name, function* () { const a = yield I.ext({ q: 1 }); got[name] = a.who; });
    m.install(mk("a")); m.install(mk("b"));
    m.settle();
    assert.deepStrictEqual(got, { a: "a", b: "b" });
    assert.deepStrictEqual(asked.sort(), ["a", "b"]);
  });

  await check("失败的种类 (AsyncKind.v): 外部拒绝是 external, 程序的 fail 与抛错是 program, 操作被拒、获取失败是 operation", () => {
    const m = new Manager({ world: () => undefined });
    m.install(P.tools_host);
    const g = m.install(P.greeter);
    const pf = m.install(prog("pf", function* () { yield I.fail("boom"); }));
    const pe = m.install(prog("pe", function* () { throw new Error("oops"); }));
    const op = m.install(prog("op", function* () { yield I.put("tools", { name: "x", tag: "forged" }); }, { inject: ["tools"] }));
    const acq = m.install(prog("acq", function* () { yield I.resource(prim("interval"), [-1, () => {}]); }));
    m.settle();
    assert.deepStrictEqual(m.failure(g), { kind: "external", why: "external: refused" });
    assert.strictEqual(m.failure(pf).kind, "program");
    assert.strictEqual(m.failure(pe).kind, "program");
    assert.strictEqual(m.failure(op).kind, "operation");
    assert.strictEqual(m.failure(acq).kind, "operation");
    assert.strictEqual(m.fibers.get(g).phase, "inactive");
    assert.strictEqual(greet(m).kind, "absent"); // 失败之前什么也没登记
  });

  await check("没有世界、回答不是数据: 都是外部拒绝", () => {
    const m = new Manager();
    m.install(P.tools_host);
    const g = m.install(P.greeter);
    m.settle();
    assert.deepStrictEqual(m.failure(g), { kind: "external", why: "external: no world" });
    const m2 = new Manager({ world: () => ({ mode: () => "loud" }) });
    m2.install(P.tools_host);
    const g2 = m2.install(P.greeter);
    m2.settle();
    assert.strictEqual(m2.failure(g2).kind, "external");
    assert.match(m2.failure(g2).why, /answer is not data/);
  });

  await check("回答经克隆后冻结: 世界事后改动它的对象不影响程序看到的; 程序也改不了回答", () => {
    const src = { mode: "loud" };
    let seen = null;
    const m = new Manager({ world: () => src });
    m.install(prog("peek", function* () { seen = yield I.ext({ q: 1 }); }));
    m.settle();
    src.mode = "quiet";
    assert.strictEqual(seen.mode, "loud");
    assert.ok(Object.isFrozen(seen));
  });

  await check("回答是 promise: 回答到来之前 fiber 不走; 等回答时 dispose, 回答落地后照常卸载移除", async () => {
    let release;
    const m = new Manager({ world: () => new Promise((r) => { release = () => r({ mode: "loud" }); }) });
    m.install(P.tools_host);
    const g = m.install(P.greeter);
    m.settle();
    assert.strictEqual(m.fibers.get(g).phase, "loading");
    assert.ok(m.fibers.get(g).pending?.ext);
    m.dispose(g);
    m.settle();
    assert.strictEqual(m.fibers.get(g).phase, "loading"); // 在途的读取先落地
    release();
    await m.idle();
    assert.ok(!m.fibers.has(g));
    // 同一个世界再装一次: 记住的回答直接用, 不再等
    const g2 = m.install(P.greeter);
    m.settle();
    assert.strictEqual(m.fibers.get(g2).phase, "active");
    assert.strictEqual(greet(m).value.exec("x"), "HELLO x");
  });

  await check("promise 拒绝: 外部拒绝, 种类 external", async () => {
    const m = new Manager({ world: () => Promise.reject(new Error("offline")) });
    m.install(P.tools_host);
    const g = m.install(P.greeter);
    await m.idle();
    assert.deepStrictEqual(m.failure(g), { kind: "external", why: "external: offline" });
  });

  const FIELDS = [["host", "string"], ["port", "int", 8080], ["tags", "list string", ["a"]]];
  const configured = (got) => prog("configured", function* () { got.push(yield I.ext({ kind: "pluginConfig", fields: FIELDS })); });
  await check("(read config): 补默认值, null 算缺席, 没声明的字段不在结果里; 世界的回答可以是 promise", async () => {
    for (const later of [false, true]) {
      const got = [], all = { host: "h", tags: null, other: 1 };
      const m = new Manager({ world: (name, req) => {
        assert.deepStrictEqual(req, { kind: "pluginConfig" });
        return later ? Promise.resolve(all) : all;
      } });
      m.install(configured(got));
      await m.idle();
      assert.deepStrictEqual(got, [{ host: "h", port: 8080, tags: ["a"] }]);
      assert.ok(Object.isFrozen(got[0]) && Object.isFrozen(got[0].tags));
    }
  });

  await check("(read config): 不合声明是外部失败, 一次列出全部问题, 不写出值; 改对之后 reconfigure 重来", async () => {
    const got = [], cfg = { port: "s3cret", tags: ["x", 1] };
    const m = new Manager({ world: () => ({ ...cfg }) });
    const g = m.install(configured(got));
    m.settle();
    assert.deepStrictEqual(m.failure(g), { kind: "external",
      why: "external: config: host is missing (string); port must be int, got string; tags must be list string, got list of string/number" });
    Object.assign(cfg, { host: "h", port: 1, tags: [] });
    assert.deepStrictEqual(m.reconfigure(), ["configured"]);
    m.settle();
    assert.deepStrictEqual(got, [{ host: "h", port: 1, tags: [] }]);
    cfg.other = 1; // 没声明的字段变了, 不算变化
    assert.deepStrictEqual(m.reconfigure(), []);
  });

  await check("(read config): 没有世界或世界不认得时拒绝, 不当成空配置", () => {
    for (const world of [undefined, () => undefined]) {
      const m = new Manager({ world });
      const g = m.install(configured([]));
      m.settle();
      assert.strictEqual(m.failure(g).kind, "external");
    }
  });

  console.log(`${checks} checks passed`);
})().catch((e) => { console.error(e); process.exit(1); });
