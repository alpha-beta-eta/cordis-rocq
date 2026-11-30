"use strict";
// 用法: node test/proc.js out/racket/examples.js
// 原语 process (长寿子进程, docs/PRIMITIVES.md) 在 runtime/rt.js 上: 生成的 daemon 插件, 外加几个手写的程序
// 检查进程树、自行退出与获取失败. 起的是真实的进程 (node), 只在 POSIX 上跑 (check.sh 在 WSL 中).

const path = require("path");
const assert = require("assert");
const { Manager, I, prim } = require("../runtime/rt.js");
const pipe = require("../payload/pipe.js");
const timer = require("../payload/timer.js");

const P = require(path.resolve(process.argv[2]));
const NODE = process.execPath;

let checks = 0;
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`); }

const alive = (pid) => { try { process.kill(pid, 0); return true; } catch (e) { return e.code !== "ESRCH"; } };
// SIGKILL 之后进程要等收尸才从进程表消失 (组长由我们的事件循环收, 孙进程由 init 收), 所以轮询
async function gone(pid, ms = 3000) {
  for (const end = Date.now() + ms; Date.now() < end;) {
    if (!alive(pid)) return true;
    await new Promise((r) => setTimeout(r, 20));
  }
  return false;
}
// 等进程退出, 超时即失败 (而不是挂住)
const within = (pr, ms = 3000) =>
  Promise.race([pr, new Promise((_, rej) => setTimeout(() => rej(new Error("进程没有退出")), ms).unref())]);
const held = (m, id) => m.fibers.get(id).acc.filter((u) => u.kind === "resource").map((u) => u.handle);
const tool = (m, name) => m.contributions("tools").find((c) => c.name === name);
// 从子进程的 stdout 读一行数字 (孙进程的 pid)
const readPid = (p) => new Promise((resolve) => {
  let s = "";
  p.stdout.setEncoding("utf8");
  p.stdout.on("data", (d) => { s += d; const m = /^(\d+)\n/.exec(s); if (m) resolve(Number(m[1])); });
});
// 起一个孙进程 (同一进程组, 不占管道), 把它的 pid 写到 stdout; then 是之后要做的事
const forkGrandchild = (then) =>
  `const c=require("child_process").spawn(process.execPath,["-e","setInterval(()=>{},1e9)"],{stdio:"ignore"});` +
  `process.stdout.write(c.pid+"\\n");${then}`;

(async () => {
  const m = new Manager();
  const host = m.install(P.tools_host);
  let id = m.install(P.daemon);
  m.settle();
  let [p] = held(m, id);

  await check("装上: 子进程在运行, 载荷还没有构造, 环境只进子进程", () => {
    assert.ok(Number.isInteger(p.pid) && alive(p.pid));
    assert.strictEqual(pipe.made, 0);
    assert.strictEqual(process.env.EDSL_TAG, undefined);
    assert.strictEqual(m.resources().held.length, 1);
  });

  let exec;
  await check("载荷经句柄用子进程的管道: 工具第一次调用时构造, 回显经过子进程", async () => {
    exec = tool(m, "daemon").exec;
    assert.strictEqual(await exec("hi"), "daemon:hi");
    assert.strictEqual(pipe.made, 1);
    assert.strictEqual(typeof p.kill, "undefined"); // 拿不到 ChildProcess, kill 不了也 unref 不了
  });

  await check("卸载: 子进程被 SIGKILL 终止, 获取已释放, 旧闭包作废", async () => {
    m.dispose(id);
    m.settle();
    assert.deepStrictEqual(await within(p.exited), { code: null, signal: "SIGKILL" });
    assert.ok(await gone(p.pid));
    assert.deepStrictEqual(m.resources().held, []);
    assert.strictEqual(m.resources().released.length, 1);
    assert.deepStrictEqual(m.resources().leaked, []);
    assert.throws(() => exec("again"), /revoked/);
  });

  await check("重启: 旧进程终止, 新进程起来", async () => {
    id = m.install(P.daemon);
    m.settle();
    const [old] = held(m, id);
    m.restart(id);
    m.settle();
    [p] = held(m, id);
    assert.notStrictEqual(p.pid, old.pid);
    assert.ok(await gone(old.pid));
    assert.ok(alive(p.pid));
    m.dispose(id);
    m.settle();
    assert.ok(await gone(p.pid));
  });

  await check("进程树: 卸载时子进程起的孙进程一并终止", async () => {
    const tree = {
      name: "tree", inject: [], optional: [], provide: [],
      *body() { yield I.resource(prim("process"), [NODE, ["-e", forkGrandchild("setInterval(()=>{},1e9)")]]); },
    };
    const t = m.install(tree);
    m.settle();
    const [q] = held(m, t);
    const g = await readPid(q);
    assert.ok(alive(g));
    m.dispose(t);
    m.settle();
    assert.ok(await gone(q.pid));
    assert.ok(await gone(g), "孙进程还在");
  });

  await check("子进程自己退出: 撤销栈上的那一项照旧留着; 卸载时组里残留的孙进程照样终止, 不记泄漏", async () => {
    const quit = {
      name: "quit", inject: [], optional: [], provide: [],
      *body() { yield I.resource(prim("process"), [NODE, ["-e", forkGrandchild("process.exit(3)")]]); },
    };
    const t = m.install(quit);
    m.settle();
    const [q] = held(m, t);
    const g = await readPid(q);
    assert.deepStrictEqual(await within(q.exited), { code: 3, signal: null });
    assert.strictEqual(m.fibers.get(t).phase, "active"); // 退出不是演算里的事件
    assert.strictEqual(m.resources().held.length, 1);
    assert.ok(alive(g));
    m.dispose(t);
    m.settle();
    assert.ok(await gone(g), "孙进程还在");
    assert.deepStrictEqual(m.resources().leaked, []);
  });

  await check("启动失败 (命令不存在): 获取同步失败, fiber 失败, 已获取的前缀照常释放", () => {
    const before = timer.live();
    const bad = {
      name: "no-such", inject: [], optional: [], provide: [],
      *body() {
        yield I.resource(timer, ["first"]);
        yield I.resource(prim("process"), ["edsl-no-such-command", []]);
      },
    };
    const b = m.install(bad);
    m.settle();
    assert.match(String(m.fibers.get(b).error), /cannot start edsl-no-such-command/);
    assert.strictEqual(timer.live(), before);
    assert.deepStrictEqual(m.resources().held, []);
    m.dispose(b);
    m.settle();
  });

  await check("参数在运行时才知道, 不合法: 获取失败, 不起进程", () => {
    for (const [args, re] of [
      [["", []], /bad command/],
      [["node", ["-e", 1]], /list of strings/],
      [["node", [], { shell: true }], /unknown option shell/],
      [["node", [], { env: { A: 1 } }], /env must be a record of strings/],
    ]) {
      const bad = { name: "bad-args", inject: [], optional: [], provide: [], *body() { yield I.resource(prim("process"), args); } };
      const b = m.install(bad);
      m.settle();
      assert.match(String(m.fibers.get(b).error), re);
      m.dispose(b);
      m.settle();
    }
    assert.deepStrictEqual(m.resources().held, []);
  });

  m.dispose(host);
  m.settle();
  console.log(`${checks} checks passed`);
})().catch((e) => { console.error(e); process.exit(1); });
