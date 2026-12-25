"use strict";
// 用法: node test/worker.js out/racket/examples.js
// 原语 worker (Worker 线程, edsl/PROTOTYPE.md 10.17) 在 runtime/rt.js 上: 生成的 pool 插件, 外加 test/workers/ 下的
// 线程脚本检查 terminate 拆掉线程里的句柄、线程里起的子进程随之终止 (10.56)、脚本不存在与顶层抛错, 以及调用期作用域里的 c.worker.

const path = require("path");
const http = require("http");
const assert = require("assert");
const { Manager, I, prim, prims } = require("../runtime/rt.js");
const gate = require("../runtime/gate.js");
const timer = require("../payload/timer.js");

const P = require(path.resolve(process.argv[2]));

let checks = 0;
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`); }
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const within = (pr, ms = 3000) => {
  let t;
  return Promise.race([pr, new Promise((_, rej) => { t = setTimeout(() => rej(new Error("超时")), ms); })]).finally(() => clearTimeout(t));
};
const handles = (m, id) => m.fibers.get(id).acc.filter((u) => u.kind === "resource").map((u) => u.handle);
const tool = (m, name) => m.contributions("tools").find((c) => c.name === name);
const get = (url) => new Promise((resolve) => {
  http.get(url, { agent: false }, (res) => { let s = ""; res.on("data", (d) => (s += d)); res.on("end", () => resolve(s)); })
    .on("error", (e) => resolve(`ERR ${e.code}`));
});
// 僵尸 (已终止、没有收尸) 不算活着: 线程里起的子进程由线程的事件循环收尸, 线程拆掉之后没人收 (Linux 上读 /proc)
const zombie = (pid) => { try { return /\) Z /.test(require("fs").readFileSync(`/proc/${pid}/stat`, "utf8")); } catch (_) { return false; } };
const alive = (pid) => { try { process.kill(pid, 0); return !zombie(pid); } catch (e) { return e.code !== "ESRCH"; } };
const program = (name, args) => ({ name, inject: [], optional: [], provide: [], *body() { yield I.resource(prim("worker"), args); } });
const first = (w, event) => new Promise((r) => w.on(event, r));

(async () => {
  const m = new Manager();
  const host = m.install(P.tools_host);
  let id = m.install(P.pool);
  m.settle();

  await check("装上: 线程在运行, data 交到线程里; 工具经消息与线程往返", async () => {
    assert.strictEqual(m.resources().held.length, 1);
    assert.strictEqual(await within(tool(m, "square").exec(7)), 21);
  });

  await check("卸载: 线程 terminate, 获取已释放; 之后 postMessage 抛错", async () => {
    const [w] = handles(m, id);
    m.dispose(id);
    m.settle();
    assert.strictEqual(typeof (await within(w.exited)), "number");
    assert.throws(() => w.postMessage(1), /released/);
    assert.deepStrictEqual(m.resources().held, []);
    assert.deepStrictEqual(m.resources().leaked, []);
  });

  await check("terminate 拆掉线程里的句柄: 线程起的 HTTP 服务器随之关闭, 释放之后线程的消息不再交给载荷", async () => {
    const b = m.install(program("serve", ["test/workers/serve.js"]));
    m.settle();
    const [w] = handles(m, b);
    const { port } = await within(first(w, "message"));
    assert.strictEqual(await get(`http://127.0.0.1:${port}/`), "from worker");
    const got = [];
    w.on("message", (x) => got.push(x));
    w.postMessage("chatter"); // 线程每 5 毫秒发一条
    await sleep(50);
    m.dispose(b);
    m.settle();
    const n = got.length;
    assert.ok(n > 0);
    await within(w.exited);
    await sleep(50);
    assert.strictEqual(got.length, n);
    assert.match(await get(`http://127.0.0.1:${port}/`), /^ERR ECONN(REFUSED|RESET)$/);
  });

  await check("宿主已把消息排进队列, 随后释放: 载荷收不到 (先作废、再 terminate)", async () => {
    const wt = require("worker_threads");
    const Real = wt.Worker;
    let inst = null;
    wt.Worker = class extends Real { constructor(...a) { super(...a); inst = this; } }; // 记下实例, 相当于宿主那一侧
    let b;
    try { b = m.install(program("square", ["payload/square.js", { data: { factor: 1 } }])); m.settle(); }
    finally { wt.Worker = Real; }
    const [w] = handles(m, b);
    const got = [];
    w.on("message", (x) => got.push(x));
    m.dispose(b);
    m.settle();
    inst.emit("message", "queued before release"); // 宿主已取出、尚未交出的消息
    assert.deepStrictEqual(got, []);
    await within(w.exited);
  });

  await check("线程里起的子进程登记给主线程 (worker-children.js): terminate 之后它也被终止", async () => {
    // 模块闸门 (EDSL_GATE=1) 会在线程里拒绝这个 require (test/gate.js 查); 这里看的是闸门关着时的逆, 暂时关掉
    const off = gate.active() ? gate.useGate() : null;
    if (off) off();
    try {
      const b = m.install(program("spawn", ["test/workers/spawn.js"]));
      m.settle();
      const [w] = handles(m, b);
      const { child } = await within(first(w, "message"));
      assert.ok(alive(child));
      await sleep(50); // pid 经 BroadcastChannel 报到主线程
      m.dispose(b);
      m.settle();
      await within(w.exited);
      for (let i = 0; i < 50 && alive(child); i++) await sleep(20);
      assert.ok(!alive(child));
    } finally { if (off) gate.useGate(); }
  });

  await check("闸门看不到的 process.getBuiltinModule 也登记上; 已经退出的子进程不再算", async () => {
    const b = m.install(program("builtin", ["test/workers/builtin.js"]));
    m.settle();
    const [w] = handles(m, b);
    const { child, brief } = await within(first(w, "message"));
    for (let i = 0; i < 50 && alive(brief); i++) await sleep(20);
    await sleep(50);
    const leaked = m.resources().leaked.length;
    m.dispose(b);
    m.settle();
    await within(w.exited);
    for (let i = 0; i < 50 && alive(child); i++) await sleep(20);
    assert.ok(!alive(child));
    assert.strictEqual(m.resources().leaked.length, leaked);
  });

  await check("脚本不存在: 获取同步被拒 (不等 online), fiber 失败, 已获取的前缀照常释放", () => {
    const before = timer.live();
    const b = m.install({ name: "nope", inject: [], optional: [], provide: [],
      *body() { yield I.resource(timer, ["first"]); yield I.resource(prim("worker"), ["test/workers/no-such.js"]); } });
    m.settle();
    assert.match(String(m.fibers.get(b).error), /no script test\/workers\/no-such\.js/);
    assert.strictEqual(timer.live(), before);
    m.dispose(b);
    m.settle();
  });

  await check("脚本顶层抛错: 线程退出, 错误交给载荷; 撤销栈上的那一项照旧留着, 不触发重载; 卸载时不记泄漏", async () => {
    const b = m.install(program("throw", ["test/workers/throw.js"]));
    m.settle();
    const [w] = handles(m, b);
    const err = first(w, "error");
    assert.match(await within(err), /boom in worker/);
    assert.strictEqual(await within(w.exited), 1);
    assert.strictEqual(m.fibers.get(b).phase, "active");
    m.dispose(b);
    m.settle();
    assert.deepStrictEqual(m.resources().leaked, []);
  });

  await check("重启: 旧线程 terminate, 新线程起来", async () => {
    id = m.install(P.pool);
    m.settle();
    const [old] = handles(m, id);
    m.restart(id);
    m.settle();
    const [now] = handles(m, id);
    assert.notStrictEqual(now, old);
    await within(old.exited);
    assert.strictEqual(await within(tool(m, "square").exec(5)), 15);
    m.dispose(id);
    m.settle();
  });

  await check("参数在运行时才知道, 不合法: 同步拒绝", () => {
    for (const [args, re] of [
      [[""], /bad script/],
      [["payload/square.js", { resourceLimits: {} }], /unknown option resourceLimits/],
      [["payload"], /no script payload/],
    ]) {
      const b = m.install(program("bad", args));
      m.settle();
      assert.match(String(m.fibers.get(b).error), re);
      m.dispose(b);
      m.settle();
    }
    assert.deepStrictEqual(m.resources().held, []);
  });

  await check("调用期作用域: c.worker 登记在作用域里; 线程自己退出即移出; 关闭作用域即 terminate", async () => {
    const s = prims.calls.acquire();
    const w1 = s.worker("payload/square.js", { data: { factor: 2 } });
    const w2 = s.worker("test/workers/throw.js");
    w2.on("error", () => {});
    assert.strictEqual(s.active, 2);
    await within(w2.exited);
    await sleep(0);
    assert.strictEqual(s.active, 1);
    const reply = first(w1, "message");
    w1.postMessage(4);
    assert.strictEqual(await within(reply), 8);
    prims.calls.release(s);
    await within(w1.exited);
    assert.throws(() => w1.postMessage(1), /released/);
    assert.throws(() => s.worker("payload/square.js"), /scope closed/);
  });

  m.dispose(host);
  m.settle();
  console.log(`${checks} checks passed`);
})().catch((e) => { console.error(e); process.exit(1); });
