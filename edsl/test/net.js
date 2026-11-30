"use strict";
// 用法: node test/net.js out/racket/examples.js
// 原语 listen (监听端口的 HTTP 服务器) 与 connect (出站的 WebSocket 连接) 在 runtime/rt.js 上, 都是异步获取:
// 生成的 web、link 插件, 外加手写的程序检查端口冲突、等回答时 dispose 与 restart (在途的获取先落地)、connect
// 的获取超时、对端断开, 以及调用期作用域里的
// 这两个原语. 起的是真实的套接字; link 要用 127.0.0.1:18644.

const path = require("path");
const http = require("http");
const net = require("net");
const assert = require("assert");
const { Manager, I, prim, prims } = require("../runtime/rt.js");
const { wsServer } = require("./wsserver.js");
const hello = require("../payload/hello.js");
const timer = require("../payload/timer.js");

const P = require(path.resolve(process.argv[2]));
const WS_PORT = 18644;

let checks = 0;
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`); }
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
// 等兑现, 超时即失败. 计时器要 ref: keep-alive 的空闲套接字是 unref 的, 否则进程会在关闭事件到达之前退出
const within = (pr, ms = 3000) => {
  let t;
  return Promise.race([pr, new Promise((_, rej) => { t = setTimeout(() => rej(new Error("超时")), ms); })])
    .finally(() => clearTimeout(t));
};
const handles = (m, id) => m.fibers.get(id).acc.filter((u) => u.kind === "resource").map((u) => u.handle);
const tool = (m, name) => m.contributions("tools").find((c) => c.name === name);

// GET,返回正文;agent 给定时用它(keep-alive)
const get = (url, agent) => new Promise((resolve, reject) => {
  const req = http.get(url, { agent: agent ?? false }, (res) => { // 不给 agent 时不复用连接 (全局 agent 默认 keep-alive)
    let s = ""; res.setEncoding("utf8"); res.on("data", (d) => (s += d)); res.on("end", () => resolve({ body: s, socket: req.socket }));
  });
  req.on("error", reject);
});
// 连不上: 被拒, 或者在监听套接字真正关掉之前到达而被重置 (处理器都收不到请求)
const refused = (url) => get(url).then(() => false, (e) => e.code === "ECONNREFUSED" || e.code === "ECONNRESET");
// 一个当前空着的端口
const freePort = () => new Promise((r) => { const s = net.createServer().listen(0, "127.0.0.1", () => { const p = s.address().port; s.close(() => r(p)); }); });
// 端口能不能绑上(释放之后应当立刻能)
const bindable = (port) => new Promise((r) => {
  const s = net.createServer();
  s.once("error", () => r(false));
  s.listen(port, "127.0.0.1", () => s.close(() => r(true)));
});
const fixed = (name, port, pre = false) => ({
  name, inject: [], optional: [], provide: [],
  *body() {
    if (pre) yield I.resource(timer, [name]);
    yield I.resource(prim("listen"), [port, (req, res) => res.end(name)]);
  },
});

(async () => {
  const m = new Manager();
  const host = m.install(P.tools_host);

  // ------------------------------------------------ listen
  let id = m.install(P.web);
  m.settle();
  await check("等绑定的回答时 fiber 不走: 还没有 put; 回答到来后提交", async () => {
    assert.strictEqual(m.fibers.get(id).phase, "loading");
    assert.ok(m.fibers.get(id).pending);
    assert.strictEqual(tool(m, "web"), undefined);
    await m.idle();
    assert.strictEqual(m.fibers.get(id).phase, "active");
    assert.strictEqual(m.resources().held.length, 1);
  });

  let url;
  await check("装上: 端口由系统选, 只有载荷知道; 处理器第一个请求到来时才构造", async () => {
    assert.strictEqual(hello.made, 0);
    url = tool(m, "web").exec();
    assert.match(url, /^http:\/\/127\.0\.0\.1:\d+\/$/);
    assert.strictEqual((await get(url + "a")).body, "hello /a");
    assert.strictEqual(hello.made, 1);
  });

  await check("卸载: 停止监听, keep-alive 的连接一并销毁, 获取已释放", async () => {
    const agent = new http.Agent({ keepAlive: true });
    const { socket } = await get(url + "k", agent);
    const sockClosed = new Promise((r) => socket.once("close", r));
    assert.ok(!socket.destroyed);
    m.dispose(id);
    await m.idle();
    await within(sockClosed);
    assert.ok(await refused(url));
    assert.deepStrictEqual(m.resources().held, []);
    assert.deepStrictEqual(m.resources().leaked, []);
    agent.destroy();
  });

  await check("卸载: 在途的请求与升级过的连接也一并销毁 (server.close 只关空闲连接)", async () => {
    const a = m.install({ name: "slow", inject: [], optional: [], provide: [],
      *body() { yield I.resource(prim("listen"), [0, () => { /* 不应答 */ }]); } });
    await m.idle();
    const [s] = handles(m, a);
    s.upgrade((req, sock) => { sock.write("HTTP/1.1 101 Switching Protocols\r\nUpgrade: x\r\nConnection: Upgrade\r\n\r\n"); });
    const inflight = get(`http://127.0.0.1:${s.port}/slow`).then(() => "answered", (e) => e.code);
    const upgraded = await new Promise((resolve, reject) => {
      const req = http.request({ host: "127.0.0.1", port: s.port, agent: false, headers: { Connection: "Upgrade", Upgrade: "x" } });
      req.on("upgrade", (res, sock) => resolve(sock));
      req.on("error", reject);
      req.end();
    });
    const upClosed = new Promise((r) => upgraded.once("close", r));
    await sleep(50);
    m.dispose(a);
    await m.idle();
    assert.strictEqual(await within(inflight), "ECONNRESET");
    await within(upClosed);
  });

  const port = await freePort();
  await check("固定端口被别人占着: 后来的获取被拒, fiber 失败, 已获取的前缀照常释放; 先来的不受影响", async () => {
    const a = m.install(fixed("a", port));
    await m.idle();
    const before = timer.live();
    const b = m.install(fixed("b", port, true));
    await m.idle();
    assert.match(String(m.fibers.get(b).error), /EADDRINUSE/);
    assert.strictEqual(timer.live(), before);
    assert.strictEqual((await get(`http://127.0.0.1:${port}/`)).body, "a");
    m.dispose(b); m.dispose(a);
    await m.idle();
    assert.ok(await bindable(port));
  });

  await check("固定端口上 restart: 释放之后端口立刻可以重新绑定", async () => {
    const a = m.install(fixed("a", port));
    await m.idle();
    m.restart(a);
    await m.idle();
    assert.strictEqual(m.fibers.get(a).phase, "active", String(m.fibers.get(a).error));
    assert.strictEqual((await get(`http://127.0.0.1:${port}/`)).body, "a");
    m.dispose(a);
    await m.idle();
  });

  await check("等绑定的回答时 dispose: 在途的获取先落地 (提交进撤销栈), 再照常卸载、由撤销栈释放; 端口空出", async () => {
    const before = m.resources().released.length;
    const a = m.install(fixed("a", port));
    m.settle();
    assert.ok(m.fibers.get(a).pending);
    m.dispose(a);
    m.settle();
    // 回答到来之前不转去卸载: fiber 还在加载, 等着
    assert.strictEqual(m.fibers.get(a).phase, "loading");
    await m.idle();
    assert.ok(!m.fibers.has(a));
    assert.strictEqual(m.resources().released.length, before + 1); // 经撤销栈释放, 有令牌
    assert.deepStrictEqual(m.resources().held, []);
    assert.ok(await bindable(port));
  });

  await check("等绑定的回答时 restart: 推迟到提交之后; 旧服务器经撤销栈释放, 新的起来", async () => {
    const before = m.resources().released.length;
    const a = m.install(fixed("a", port));
    m.settle();
    assert.ok(m.fibers.get(a).pending);
    assert.strictEqual(m.restart(a), true);
    assert.strictEqual(m.fibers.get(a).phase, "loading");
    await m.idle();
    assert.strictEqual(m.fibers.get(a).phase, "active", String(m.fibers.get(a).error));
    assert.strictEqual(m.resources().released.length, before + 1);
    assert.strictEqual((await get(`http://127.0.0.1:${port}/`)).body, "a");
    m.dispose(a);
    await m.idle();
  });

  await check("参数在运行时才知道, 不合法: 同步拒绝 (host 只收 IP 字面量, 不经 DNS)", async () => {
    for (const [args, re] of [
      [[70000, () => {}], /bad port/],
      [[0, "x"], /not a function/],
      [[0, () => {}, { host: "localhost" }], /IP literal/],
      [[0, () => {}, { backlog: 1 }], /unknown option backlog/],
    ]) {
      const b = m.install({ name: "bad", inject: [], optional: [], provide: [], *body() { yield I.resource(prim("listen"), args); } });
      await m.idle();
      assert.match(String(m.fibers.get(b).error), re);
      m.dispose(b);
      await m.idle();
    }
  });

  // ------------------------------------------------ connect
  const srv = wsServer(WS_PORT);
  await srv.ready;

  await check("出站连接: 连上才提交; 工具经连接收发; 卸载即由客户端发起关闭, 之后 send 抛错", async () => {
    id = m.install(P.link);
    await m.idle();
    const [w] = handles(m, id);
    assert.strictEqual(srv.conns.size, 1);
    assert.strictEqual([...srv.conns][0].path, "/edsl");
    assert.strictEqual(await tool(m, "link").exec("hi"), "echo:hi");
    const c = [...srv.conns][0];
    m.dispose(id);
    await m.idle();
    assert.deepStrictEqual({ ...(await within(w.closed)) }, { code: 1000, reason: "" });
    assert.ok(c.closedByClient);
    assert.throws(() => w.send("x"), /released/);
    assert.deepStrictEqual(m.resources().held, []);
  });

  await check("对端断开: 撤销栈上的那一项照旧留着, 不触发重载; 卸载时不记泄漏", async () => {
    id = m.install(P.link);
    await m.idle();
    const [w] = handles(m, id);
    srv.dropAll();
    await within(w.closed);
    assert.strictEqual(m.fibers.get(id).phase, "active");
    m.dispose(id);
    await m.idle();
    assert.deepStrictEqual(m.resources().leaked, []);
  });

  await check("连不上: 获取被拒, fiber 失败", async () => {
    const p2 = await freePort();
    const b = m.install({ name: "nowhere", inject: [], optional: [], provide: [],
      *body() { yield I.resource(prim("connect"), [`ws://127.0.0.1:${p2}/`]); } });
    await m.idle();
    assert.match(String(m.fibers.get(b).error), /cannot connect/);
    m.dispose(b);
    await m.idle();
  });

  // 接受 TCP 连接但从不回 WebSocket 握手的对端
  // 要 resume: 不读数据的套接字读不到对端的 FIN, 永远不会 close, 看起来就像客户端没关
  const mute = net.createServer((s) => { s.resume(); mute.socks.add(s); s.on("close", () => mute.socks.delete(s)); s.on("error", () => {}); });
  mute.socks = new Set();
  await new Promise((r) => mute.listen(0, "127.0.0.1", r));
  const muteUrl = `ws://127.0.0.1:${mute.address().port}/`;
  const hang = (name, timeout) => ({ name, inject: [], optional: [], provide: [],
    *body() { yield I.resource(prim("connect"), [muteUrl, { timeout }]); } });

  await check("对端不回握手: 获取超时即被拒, fiber 失败, 半开的连接关掉", async () => {
    const t0 = Date.now();
    const b = m.install(hang("mute", 200));
    await m.idle();
    assert.match(String(m.fibers.get(b).error), /timed out after 200 ms/);
    assert.ok(Date.now() - t0 < 2000);
    for (let i = 0; i < 100 && mute.socks.size; i++) await sleep(10);
    assert.strictEqual(mute.socks.size, 0);
    m.dispose(b);
    await m.idle();
  });

  await check("等握手时 dispose: 卸载等到获取超时为止 (等待有上界), 之后照常移除, 没有残留", async () => {
    const b = m.install(hang("mute2", 300));
    m.settle();
    m.dispose(b);
    m.settle();
    assert.strictEqual(m.fibers.get(b).phase, "loading");
    const t0 = Date.now();
    await m.idle();
    const waited = Date.now() - t0;
    assert.ok(waited >= 200 && waited < 2000, `waited ${waited} ms`);
    assert.ok(!m.fibers.has(b));
    assert.deepStrictEqual(m.resources().held, []);
  });

  await check("connect 的选项在运行时才知道, 不合法: 同步拒绝", async () => {
    for (const [args, re] of [
      [[muteUrl, { retry: 1 }], /unknown option retry/],
      [[muteUrl, { timeout: 0 }], /bad timeout 0/],
      [["http://x/"], /bad url/],
    ]) {
      const b = m.install({ name: "bad-c", inject: [], optional: [], provide: [], *body() { yield I.resource(prim("connect"), args); } });
      await m.idle();
      assert.match(String(m.fibers.get(b).error), re);
      m.dispose(b);
      await m.idle();
    }
  });

  // ------------------------------------------------ 调用期作用域里的 listen 与 connect
  await check("调用期作用域: listen 与 connect 登记在作用域里; 断开即移出; 关闭作用域即停止监听、关闭连接", async () => {
    const s = prims.calls.acquire();
    const l = await s.listen(0, (req, res) => res.end("in scope"));
    const w1 = await s.connect(`ws://127.0.0.1:${WS_PORT}/one`);
    const w2 = await s.connect(`ws://127.0.0.1:${WS_PORT}/two`);
    assert.strictEqual(s.active, 3);
    assert.strictEqual((await get(`http://127.0.0.1:${l.port}/`)).body, "in scope");
    for (const c of srv.conns) if (c.path === "/two") c.sock.destroy();
    await within(w2.closed);
    await sleep(0);
    assert.strictEqual(s.active, 2);
    prims.calls.release(s);
    assert.ok(await refused(`http://127.0.0.1:${l.port}/`));
    assert.strictEqual((await within(w1.closed)).code, 1000);
  });

  await check("调用期作用域在 listen 等回答时关闭: 绑上之后立即释放, 调用者被拒", async () => {
    const s = prims.calls.acquire();
    const pending = s.listen(port, (req, res) => res.end("late"));
    prims.calls.release(s);
    await assert.rejects(pending, /scope closed/);
    assert.ok(await bindable(port));
  });

  await srv.close();
  for (const s of mute.socks) s.destroy();
  await new Promise((r) => mute.close(r));
  m.dispose(host);
  await m.idle();
  console.log(`${checks} checks passed`);
})().catch((e) => { console.error(e); process.exit(1); });
