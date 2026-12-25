"use strict";
// 用法: node test/gate.js
// 运行时的模块闸门 (runtime/gate.js, edsl/PROTOTYPE.md 10.22) 在 runtime/rt.js 上: test/gate/ 下的载荷按角色 require 效应模块,
// 闭包载荷被拒 (直接、经帮手模块、模块顶层、import()、角色变严之后), 资源模块放行, Worker 脚本只拒逃出线程的;
// 宿主不受影响; process.getBuiltinModule 等几种写法闸门管不到, 作为已知漏洞断言它们照样拿到 child_process.
// check.sh 以 EDSL_GATE=1 跑全部运行时测试, 这里先关掉, 从"闸门关着"开始.

const path = require("path");
const assert = require("assert");
const { Manager, I, payload, prims } = require("../runtime/rt.js");
const gate = require("../runtime/gate.js");
const { EFFECT_MODULES } = require("../runtime/roles.js");

let checks = 0;
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`); }
const within = (pr, ms = 5000) => {
  let t;
  return Promise.race([pr, new Promise((_, rej) => { t = setTimeout(() => rej(new Error("超时")), ms); })]).finally(() => clearTimeout(t));
};
const refused = (f, what) => assert.throws(f, (e) => e.code === "ERR_EDSL_GATE" && e.message.includes(what), `应被闸门拒绝: ${what}`);
const lazy = (p, ...args) => I.lazy(`test/gate/${p}`, args);
const file = (p) => path.resolve(__dirname, "gate", p);
const program = (name, body) => ({ name, inject: [], optional: [], provide: [], body });
const handles = (m, id) => m.fibers.get(id).acc.filter((u) => u.kind === "resource").map((u) => u.handle);
const first = (w, event) => new Promise((r) => w.on(event, r));

if (gate.active()) gate.useGate()(); // EDSL_GATE=1 时 rt.js 已经打开

(async () => {
  await check("闸门默认不开: 闭包载荷照样 require 到 child_process", () => {
    assert.strictEqual(gate.active(), false);
    assert.strictEqual(lazy("direct.js")(), "function");
  });

  // 宿主先加载 hostlib.js: 之后载荷引用它时它不归载荷
  const hostlib = require("./gate/hostlib.js");
  gate.useGate();

  await check("闭包载荷直接 require child_process (含 node: 前缀): 拒绝, 错误码 ERR_EDSL_GATE; 每次都拒绝", () => {
    const f = lazy("direct.js");
    refused(f, 'closure payload test/gate/direct.js may not require "child_process"');
    refused(f, "child_process");
    refused(lazy("direct.js", "node"), '"node:child_process"');
    assert.strictEqual(gate.roleOf(file("direct.js")), "closure");
  });

  await check("闭包载荷经帮手模块间接起进程: 帮手模块继承闭包的角色, 拒绝", () => {
    refused(lazy("indirect.js"), 'closure payload test/gate/lib/spawner.js may not require "child_process"');
    assert.strictEqual(gate.roleOf(file("lib/spawner.js")), "closure");
  });

  await check("模块顶层 require 效应模块: 构造时拒绝, 再调用也拒绝 (模块没有留在缓存里)", () => {
    const f = lazy("toplevel.js");
    refused(f, '"timers"');
    refused(f, '"timers"');
  });

  await check("import() 经同一个解析钩子: 兑现为拒绝", async () => {
    await assert.rejects(lazy("dynamic.js")(), (e) => e.code === "ERR_EDSL_GATE");
  });

  await check("与 lint 同一张表: 闭包载荷 require 表里每个效应模块都被拒, 表外的 (fs、path、crypto) 放行", () => {
    const f = lazy("any.js");
    for (const b of EFFECT_MODULES) refused(() => f(b), `"${b}"`);
    for (const b of EFFECT_MODULES) refused(() => f(`node:${b}`), `"node:${b}"`);
    assert.strictEqual(lazy("allowed.js")("/a/b.txt"), "b.txt function function");
  });

  await check("资源模块是逃生口: 直接与经帮手模块 require child_process 都放行", () => {
    const m = new Manager();
    const id = m.install(program("hatch", function* () { yield I.resource(payload("test/gate/resource.js"), []); }));
    m.settle();
    assert.deepStrictEqual(handles(m, id), [{ direct: "function", helper: "function" }]);
    assert.strictEqual(gate.roleOf(file("resource.js")), "resource");
    assert.strictEqual(gate.roleOf(file("lib/eager.js")), "resource");
    m.dispose(id);
    m.settle();
  });

  await check("角色变严: 闭包载荷引用资源模块加载过的 lib/eager.js, 它改按闭包算; 它顶层早已 require 的 child_process 被查出, 拒绝, 之后也拒绝", () => {
    const f = lazy("sub/shared.js");
    refused(f, 'closure payload test/gate/lib/eager.js may not require "child_process" (required earlier');
    refused(f, "lib/eager.js");
    assert.strictEqual(gate.roleOf(file("lib/eager.js")), "closure");
  });

  await check("已知漏洞 (10.22): 同一目录、同一请求字符串的 require 命中 Node 的相对解析缓存, 钩子不运行, 已查出要拒绝的 lib/eager.js 照样拿到", () => {
    assert.strictEqual(lazy("same-dir.js")(), "function");
  });

  await check("Worker 脚本: worker_threads、计时器 (全局的与 timers 模块) 放行, child_process 在线程里被拒", async () => {
    const w = prims.worker.acquire("test/gate/worker-timers.js");
    w.postMessage("go");
    assert.deepStrictEqual(await within(first(w, "message")), { timers: "function", cp: "ERR_EDSL_GATE" });
    prims.worker.release(w);
    await within(w.exited);
  });

  await check("Worker 脚本顶层 require child_process (test/workers/spawn.js): 线程报错退出, 子进程没有起来", async () => {
    const w = prims.worker.acquire("test/workers/spawn.js");
    const got = [];
    w.on("message", (x) => got.push(x));
    const err = await within(first(w, "error"));
    assert.match(err, /gate: worker script test\/workers\/spawn\.js may not require "child_process"/);
    await within(w.exited);
    assert.deepStrictEqual(got, []);
  });

  await check("宿主不受影响: 测试自己、rt.js 的 process 原语照用 child_process; 宿主先加载的模块不归载荷", async () => {
    assert.strictEqual(typeof require("child_process").spawn, "function");
    const p = prims.process.acquire(process.execPath, ["-e", "process.exit(3)"]);
    assert.strictEqual((await within(p.exited)).code, 3);
    assert.strictEqual(lazy("via-host.js")(), "function"); // 漏洞的另一面: 宿主已缓存的模块里的 require 闸门不管
    assert.strictEqual(gate.roleOf(file("hostlib.js")), undefined);
    assert.strictEqual(hostlib(), "function");
  });

  await check("已知漏洞 (10.22): getBuiltinModule、process.mainModule、require.main、module.parent 经宿主拿到 child_process", () => {
    for (const how of ["getBuiltinModule", "mainModule", "requireMain", "moduleParent"])
      assert.strictEqual(lazy("holes.js", how)(), "function", how);
  });

  console.log(`${checks} checks passed`);
  process.exit(0);
})().catch((e) => { console.error(e); process.exit(1); });
