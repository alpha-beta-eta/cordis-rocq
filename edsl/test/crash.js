"use strict";
// 用法: node test/crash.js out/racket/examples.js
// edsl/PROTOTYPE.md 10.56 在 runtime/rt.js 上: 资源自己结束即所在 fiber 外部失败 (crash 选项: process、worker、connect),
// connect 的重连策略, worker 的 limits, 裸 TCP 服务器 tcp. 生成的 echo、backend、relink 插件, 外加手写的程序.
// relink 与手写的连接用 127.0.0.1:18644 (同 test/net.js, 两个测试不同时跑).

const path = require("path");
const net = require("net");
const assert = require("assert");
const { Manager, I, prim } = require("../runtime/rt.js");
const { wsServer } = require("./wsserver.js");
const timer = require("../payload/timer.js");

const P = require(path.resolve(process.argv[2]));
const WS_PORT = 18644;

let checks = 0;
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`); }
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const within = (pr, ms = 5000) => {
  let t;
  return Promise.race([pr, new Promise((_, rej) => { t = setTimeout(() => rej(new Error("超时")), ms); })]).finally(() => clearTimeout(t));
};
const until = async (f, ms = 5000) => { const t0 = Date.now(); while (!f()) { if (Date.now() - t0 > ms) throw new Error("超时"); await sleep(10); } };
const handles = (m, id) => m.fibers.get(id).acc.filter((u) => u.kind === "resource").map((u) => u.handle);
const tool = (m, name) => m.contributions("tools").find((c) => c.name === name);
const alive = (pid) => { try { process.kill(pid, 0); return true; } catch (e) { return e.code !== "ESRCH"; } };
const phase = (m, id) => m.fibers.get(id).phase;
// TCP 往返: 连上, 写一行, 等回信
const talk = (port, text) => new Promise((resolve, reject) => {
  const s = net.connect(port, "127.0.0.1", () => s.write(text));
  s.setEncoding("utf8");
  s.once("data", (d) => { s.end(); resolve(d); });
  s.once("error", reject);
});
const freePort = () => new Promise((r) => { const s = net.createServer().listen(0, "127.0.0.1", () => { const p = s.address().port; s.close(() => r(p)); }); });

(async () => {
  const m = new Manager();
  m.install(P.tools_host);
  m.settle();

  // ---------------------------------------------------------------- tcp
  await check("tcp: 端口 0 由系统选; 连接交给处理器 (载荷闭包); 工具交出实际地址", async () => {
    const id = m.install(P.echo);
    await m.idle();
    assert.strictEqual(phase(m, id), "active");
    const addr = tool(m, "echo").exec();
    const port = Number(addr.split(":")[1]);
    assert.strictEqual(await within(talk(port, "hi")), "echo:hi");
    // 卸载: 停止监听, 开着的连接一并销毁
    const s = net.connect(port, "127.0.0.1");
    s.on("error", () => {});
    await new Promise((r) => s.once("connect", r));
    const closed = new Promise((r) => s.once("close", r));
    m.dispose(id);
    m.settle();
    await within(closed);
    await assert.rejects(talk(port, "x"), (e) => e.code === "ECONNREFUSED");
  });

  await check("tcp: 端口是登记名, 被占即获取被拒 (fiber 失败, 前缀照常释放); 与 listen 共用端口空间", async () => {
    const port = await freePort();
    const a = m.install({ name: "a", inject: [], optional: [], provide: [], *body() { yield I.resource(prim("tcp"), [port, () => {}]); } });
    await m.idle();
    const before = timer.live();
    const b = m.install({ name: "b", inject: [], optional: [], provide: [],
      *body() { yield I.resource(timer, ["b"]); yield I.resource(prim("listen"), [port, () => {}]); } });
    await m.idle();
    assert.match(String(m.fibers.get(b).error), /EADDRINUSE/);
    assert.strictEqual(timer.live(), before);
    m.dispose(a); m.dispose(b);
    m.settle();
  });

  await check("tcp: 坏参数在获取时被拒", () => {
    for (const args of [[70000, () => {}], [0, "x"], [0, () => {}, { backlog: 1 }], [0, () => {}, { host: "localhost" }]]) {
      const id = m.install({ name: "bad", inject: [], optional: [], provide: [], *body() { yield I.resource(prim("tcp"), args); } });
      m.settle();
      assert.match(String(m.fibers.get(id).error), /^acquire: tcp: /);
      m.dispose(id);
      m.settle();
    }
  });

  // ---------------------------------------------------------------- process crash
  await check("process 带 crash: 子进程自己退出即 fiber 外部失败, 登记的工具撤回; restart 不起作用, reset 才重来 (新进程)", async () => {
    const id = m.install(P.backend);
    m.settle();
    const pid = tool(m, "backend").exec();
    assert.ok(alive(pid));
    process.kill(pid, "SIGKILL");
    await until(() => m.fibers.get(id).error !== null);
    m.settle();
    assert.strictEqual(phase(m, id), "inactive");
    assert.deepStrictEqual(m.failure(id), { kind: "external", why: "crash: process exited (SIGKILL)" });
    assert.strictEqual(tool(m, "backend"), undefined);
    assert.strictEqual(m.restart(id), false);
    m.reset(id);
    m.settle();
    assert.strictEqual(phase(m, id), "active");
    const pid2 = tool(m, "backend").exec();
    assert.notStrictEqual(pid2, pid);
    // 卸载时终止的不算 crash
    m.dispose(id);
    m.settle();
    await until(() => !alive(pid2));
    assert.strictEqual(m.fibers.get(id), undefined);
  });

  await check("process 不带 crash: 自己退出照旧不触发重载 (原来的语义)", async () => {
    const id = m.install({ name: "quiet", inject: [], optional: [], provide: [],
      *body() { yield I.resource(prim("process"), [process.execPath, ["-e", "0"]]); } });
    m.settle();
    const [p] = handles(m, id);
    await within(p.exited);
    await sleep(20);
    m.settle();
    assert.strictEqual(phase(m, id), "active");
    assert.strictEqual(m.fibers.get(id).error, null);
    m.dispose(id);
    m.settle();
  });

  await check("crash 的失败对视图有效: 依赖换了提供者即清除并重新加载", async () => {
    const svc = (kind) => ({ name: `svc-${kind}`, inject: [], optional: [], provide: ["svc"], *body() { yield I.provide("svc", { kind }); } });
    const s1 = m.install(svc("one"));
    const id = m.install({ name: "dep", inject: ["svc"], optional: [], provide: [],
      *body() { yield I.read("svc"); yield I.resource(prim("process"), [process.execPath, ["-e", "process.stdin.resume()"], { crash: true }]); } });
    m.settle();
    const [p] = handles(m, id);
    process.kill(p.pid, "SIGKILL");
    await until(() => m.fibers.get(id).error !== null);
    m.settle();
    assert.strictEqual(m.failure(id).kind, "external");
    m.dispose(s1);
    const s2 = m.install(svc("two"));
    m.settle();
    assert.strictEqual(phase(m, id), "active");
    assert.strictEqual(m.fibers.get(id).error, null);
    m.dispose(id); m.dispose(s2);
    m.settle();
  });

  await check("crash 发生在等异步获取时: 在途的获取先落地、进撤销栈, 再失败并释放它", async () => {
    let resolve;
    const released = [];
    const slow = { acquire: () => new Promise((r) => { resolve = r; }), release: (h) => released.push(h) };
    const id = m.install({ name: "slow", inject: [], optional: [], provide: [],
      *body() {
        yield I.resource(prim("process"), [process.execPath, ["-e", "process.stdin.resume()"], { crash: true }]);
        yield I.resource(slow, []);
      } });
    m.settle();
    const [p] = handles(m, id);
    process.kill(p.pid, "SIGKILL");
    await until(() => m.fibers.get(id).crashAfter);
    resolve("slow-handle");
    await m.idle();
    assert.deepStrictEqual(released, ["slow-handle"]);
    assert.strictEqual(m.failure(id).kind, "external");
    assert.strictEqual(phase(m, id), "inactive");
    m.dispose(id);
    m.settle();
  });

  await check("调用期作用域里没有所在 fiber: c.process 带 crash 即被拒", async () => {
    const c = prim("calls").acquire();
    assert.throws(() => c.process(process.execPath, ["-e", "0"], { crash: true }), /crash needs an owning fiber/);
    prim("calls").release(c);
  });

  // ---------------------------------------------------------------- worker
  await check("worker 带 crash: 线程自己退出即 fiber 外部失败; 卸载时 terminate 的不算", async () => {
    const prog = (name) => ({ name, inject: [], optional: [], provide: [],
      *body() { yield I.resource(prim("worker"), ["test/workers/exit.js", { crash: true }]); } });
    const id = m.install(prog("w-exit"));
    m.settle();
    const [w] = handles(m, id);
    w.postMessage(3);
    await until(() => m.fibers.get(id).error !== null);
    m.settle();
    assert.deepStrictEqual(m.failure(id), { kind: "external", why: "crash: worker exited (3)" });
    m.dispose(id);
    m.settle();
    const id2 = m.install(prog("w-keep"));
    m.settle();
    const [w2] = handles(m, id2);
    m.dispose(id2);
    m.settle();
    await within(w2.exited);
    await sleep(20);
    assert.strictEqual(m.fibers.get(id2), undefined);
  });

  await check("worker 的 limits: 交给 resourceLimits, 撞上即线程被终止 (带 crash 时 fiber 失败)", async () => {
    const id = m.install({ name: "hog", inject: [], optional: [], provide: [],
      *body() { yield I.resource(prim("worker"), ["test/workers/hog.js", { limits: { maxOldGenerationSizeMb: 16 }, crash: true }]); } });
    m.settle();
    const [w] = handles(m, id);
    const errs = [];
    w.on("error", (e) => errs.push(e));
    await within(w.exited, 20000);
    await until(() => m.fibers.get(id).error !== null);
    assert.match(m.failure(id).why, /^crash: worker exited/);
    m.dispose(id);
    m.settle();
    for (const bad of [{ limits: { maxHeap: 1 } }, { limits: { stackSizeMb: 0 } }, { crash: "yes" }, { name: "x" }]) {
      const b = m.install({ name: "bad", inject: [], optional: [], provide: [], *body() { yield I.resource(prim("worker"), ["test/workers/exit.js", bad]); } });
      m.settle();
      assert.match(String(m.fibers.get(b).error), /^acquire: worker: /);
      m.dispose(b);
      m.settle();
    }
  });

  // ---------------------------------------------------------------- connect
  const srv = wsServer(WS_PORT);
  await srv.ready;
  let srv2 = null;
  try {
    await check("connect 的重连: 断开后按 delay·2^(n-1) 重试, 连上即恢复 (句柄不变, reconnect 监听器被调用), 断开期间 send 抛错", async () => {
      const id = m.install(P.relink);
      await m.idle();
      assert.strictEqual(phase(m, id), "active");
      const [w] = handles(m, id);
      const send = tool(m, "relink").exec;
      assert.strictEqual(await within(send("a")), "echo:a");
      const back = new Promise((r) => w.on("reconnect", r));
      srv.dropAll();
      await until(() => !w.connected);
      assert.throws(() => w.send("x"), /disconnected/);
      assert.strictEqual(await within(back), 1);
      assert.ok(w.connected);
      assert.strictEqual(await within(send("b")), "echo:b");
      assert.strictEqual(phase(m, id), "active");
      m.dispose(id);
      m.settle();
      await within(w.closed);
    });

    await check("connect 的重连: tries 次都连不上才算最终关闭 (close 监听器、closed 兑现), 带 crash 时 fiber 外部失败", async () => {
      const id = m.install(P.relink);
      await m.idle();
      const [w] = handles(m, id);
      const finals = [];
      w.on("close", (r) => finals.push(r));
      await srv.close();
      const t0 = Date.now();
      await within(w.closed);
      assert.ok(Date.now() - t0 >= 50 + 100 + 200 - 20, "三次重试的间隔");
      assert.strictEqual(finals.length, 1);
      await until(() => m.fibers.get(id).error !== null);
      m.settle();
      assert.match(m.failure(id).why, /^crash: connect closed/);
      assert.strictEqual(m.failure(id).kind, "external");
      assert.strictEqual(tool(m, "relink"), undefined);
      m.dispose(id);
      m.settle();
    });

    await check("connect: 断开后等着重试时释放, 取消重试, closed 兑现, 不算 crash", async () => {
      srv2 = wsServer(WS_PORT);
      await srv2.ready;
      const id = m.install({ name: "patient-link", inject: [], optional: [], provide: [],
        *body() { yield I.resource(prim("connect"), [`ws://127.0.0.1:${WS_PORT}/x`, { reconnect: { delay: 5000, tries: 2 }, crash: true }]); } });
      await m.idle();
      const [w] = handles(m, id);
      srv2.dropAll();
      await until(() => !w.connected);
      m.dispose(id);
      m.settle();
      await within(w.closed, 1000);
      assert.strictEqual(m.fibers.get(id), undefined);
    });

    await check("connect: 坏的重连选项在获取时被拒", async () => {
      for (const bad of [{ reconnect: { tries: 0 } }, { reconnect: { delay: -1 } }, { reconnect: { wait: 1 } }, { reconnect: 3 }]) {
        const id = m.install({ name: "bad", inject: [], optional: [], provide: [], *body() { yield I.resource(prim("connect"), [`ws://127.0.0.1:${WS_PORT}/`, bad]); } });
        m.settle();
        assert.match(String(m.fibers.get(id).error), /^acquire: connect: /);
        m.dispose(id);
        m.settle();
      }
    });
  } finally {
    await srv.close().catch(() => {});
    if (srv2) await srv2.close();
  }

  assert.deepStrictEqual(m.resources().leaked, []);
  console.log(`${checks} checks passed`);
  process.exit(0);
})().catch((e) => { console.error(e); process.exit(1); });
