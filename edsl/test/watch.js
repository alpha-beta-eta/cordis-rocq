"use strict";
// 用法: node test/watch.js out/racket/examples.js
// 原语 watch (文件监视器, edsl/PROTOTYPE.md 10.16) 在 runtime/rt.js 上: 生成的 watcher 插件监视 /tmp/edsl-watch
// (递归), 外加手写的程序检查获取失败、被监视的目录消失, 以及调用期作用域里的 c.watch. 用真实的文件系统.

const path = require("path");
const fs = require("fs");
const os = require("os");
const assert = require("assert");
const { Manager, I, prim, prims } = require("../runtime/rt.js");
const seen = require("../payload/seen.js");
const timer = require("../payload/timer.js");

const P = require(path.resolve(process.argv[2]));
const DIR = "/tmp/edsl-watch";

let checks = 0;
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`); }
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
async function waitFor(cond, ms = 3000) {
  for (const end = Date.now() + ms; Date.now() < end; await sleep(10)) if (cond()) return true;
  return false;
}
// 操作系统里还开着的监视器 (Node 的 FSEventWrap 句柄; 递归监视每个目录一个, 关闭是异步的)
const osWatchers = () => process.getActiveResourcesInfo().filter((x) => x === "FSEventWrap").length;
const watching = (m) => m.fibers.size > 0 && [...m.fibers.values()].some((f) => f.plugin.name === "watcher" && f.phase === "active");

(async () => {
  fs.rmSync(DIR, { recursive: true, force: true });
  fs.mkdirSync(path.join(DIR, "sub"), { recursive: true });
  const m = new Manager();
  const host = m.install(P.tools_host);
  let id = m.install(P.watcher);
  m.settle();

  await check("装上: 监视器已获取; 处理器还没有构造", () => {
    assert.ok(watching(m));
    assert.strictEqual(m.resources().held.length, 1);
    assert.strictEqual(seen.made, 0);
  });

  await check("文件变化交给处理器 (递归: 子目录里的也算); 处理器第一个事件到来时才构造", async () => {
    fs.writeFileSync(path.join(DIR, "a.txt"), "1");
    fs.writeFileSync(path.join(DIR, "sub", "b.txt"), "2");
    assert.ok(await waitFor(() => seen.events.some((e) => e[2] === "a.txt") && seen.events.some((e) => e[2] === "sub/b.txt")),
      JSON.stringify(seen.events));
    assert.strictEqual(seen.made, 1);
  });

  await check("卸载: 监视器关闭, 获取已释放; 之后的变化 (连卸载前一刻排进队列的) 都不再交给处理器", async () => {
    fs.writeFileSync(path.join(DIR, "c.txt"), "3"); // 事件可能已排进队列, 还没交出去
    m.dispose(id);
    m.settle();
    const n = seen.events.length;
    fs.writeFileSync(path.join(DIR, "d.txt"), "4");
    await sleep(200);
    assert.strictEqual(seen.events.length, n, JSON.stringify(seen.events.slice(n)));
    assert.strictEqual(osWatchers(), 0); // 不只是不交事件: 监视器真的关了
    assert.deepStrictEqual(m.resources().held, []);
    assert.deepStrictEqual(m.resources().leaked, []);
  });

  await check("宿主已把事件排进队列, 随后释放: 处理器收不到 (先作废、再关闭)", () => {
    const real = fs.watch;
    let queued = null;
    fs.watch = (p, o, l) => { queued = l; return real(p, o, l); }; // 截住监视器的回调, 相当于宿主已取出、尚未调用
    try {
      const q = m.install(P.watcher);
      m.settle();
      m.dispose(q);
      m.settle();
    } finally { fs.watch = real; }
    const n = seen.events.length;
    queued("change", "late.txt");
    assert.strictEqual(seen.events.length, n);
  });

  await check("依赖 (tools) 离开: 监视器随插件关闭; 回来后重新获取", async () => {
    id = m.install(P.watcher);
    m.settle();
    m.dispose(host);
    m.settle();
    assert.ok(!watching(m));
    const n = seen.events.length;
    fs.writeFileSync(path.join(DIR, "e.txt"), "5");
    await sleep(200);
    assert.strictEqual(seen.events.length, n);
    const host2 = m.install(P.tools_host);
    m.settle();
    assert.ok(watching(m));
    fs.writeFileSync(path.join(DIR, "f.txt"), "6");
    assert.ok(await waitFor(() => seen.events.some((e) => e[2] === "f.txt")));
    m.dispose(id); m.dispose(host2);
    m.settle();
  });

  await check("路径不存在: 获取同步被拒, fiber 失败, 已获取的前缀照常释放", () => {
    const before = timer.live();
    const b = m.install({ name: "nowhere", inject: [], optional: [], provide: [],
      *body() { yield I.resource(timer, ["first"]); yield I.resource(prim("watch"), ["/no/such/edsl-dir", () => {}]); } });
    m.settle();
    assert.match(String(m.fibers.get(b).error), /ENOENT/);
    assert.strictEqual(timer.live(), before);
    m.dispose(b);
    m.settle();
  });

  await check("被监视的目录消失: 撤销栈上的那一项照旧留着, 不触发重载; 卸载时不记泄漏", async () => {
    const gone = fs.mkdtempSync(path.join(os.tmpdir(), "edsl-watch-gone-"));
    const b = m.install({ name: "gone", inject: [], optional: [], provide: [],
      *body() { yield I.resource(prim("watch"), [gone, () => {}]); } });
    m.settle();
    fs.rmSync(gone, { recursive: true });
    await sleep(100);
    assert.strictEqual(m.fibers.get(b).phase, "active");
    m.dispose(b);
    m.settle();
    assert.deepStrictEqual(m.resources().leaked, []);
  });

  await check("参数在运行时才知道, 不合法: 同步拒绝", () => {
    for (const [args, re] of [
      [["", () => {}], /bad path/],
      [[DIR, "x"], /not a function/],
      [[DIR, () => {}, { interval: 1 }], /unknown option interval/],
      [[DIR, () => {}, { recursive: "yes" }], /must be a boolean/],
    ]) {
      const b = m.install({ name: "bad", inject: [], optional: [], provide: [], *body() { yield I.resource(prim("watch"), args); } });
      m.settle();
      assert.match(String(m.fibers.get(b).error), re);
      m.dispose(b);
      m.settle();
    }
    assert.deepStrictEqual(m.resources().held, []);
  });

  await check("调用期作用域: c.watch 登记在作用域里, 可以提前释放; 关闭作用域即关闭", async () => {
    const s = prims.calls.acquire();
    const got = [];
    const w1 = s.watch(DIR, (t, f) => got.push(["w1", f]));
    s.watch(DIR, (t, f) => got.push(["w2", f]));
    assert.strictEqual(s.active, 2);
    s.release(w1);
    assert.strictEqual(s.active, 1);
    fs.writeFileSync(path.join(DIR, "g.txt"), "7");
    assert.ok(await waitFor(() => got.some((e) => e[0] === "w2" && e[1] === "g.txt")));
    assert.ok(!got.some((e) => e[0] === "w1"));
    prims.calls.release(s);
    const n = got.length;
    fs.writeFileSync(path.join(DIR, "h.txt"), "8");
    await sleep(200);
    assert.strictEqual(got.length, n);
    assert.strictEqual(osWatchers(), 0);
    assert.throws(() => s.watch(DIR, () => {}), /scope closed/);
  });

  fs.rmSync(DIR, { recursive: true, force: true });
  console.log(`${checks} checks passed`);
})().catch((e) => { console.error(e); process.exit(1); });
