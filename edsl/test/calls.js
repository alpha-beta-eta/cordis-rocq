"use strict";
// 用法: node test/calls.js out/racket/examples.js
// 调用期作用域 (原语 calls, edsl/PROTOTYPE.md 10.13) 在 runtime/rt.js 上: 生成的 runner 插件起真实的短命进程,
// 外加直接对作用域的检查 (计时器用假时钟). 只在 POSIX 上跑 (check.sh 在 WSL 中).

const path = require("path");
const fs = require("fs");
const os = require("os");
const assert = require("assert");
const { Manager, prims, useClock } = require("../runtime/rt.js");
const { fakeClock } = require("./clock.js");
const run = require("../payload/run.js");

const P = require(path.resolve(process.argv[2]));
const NODE = process.execPath;

let checks = 0;
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`); }

const alive = (pid) => { try { process.kill(pid, 0); return true; } catch (e) { return e.code !== "ESRCH"; } };
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
async function gone(pid, ms = 3000) {
  for (const end = Date.now() + ms; Date.now() < end;) { if (!alive(pid)) return true; await sleep(20); }
  return false;
}
const within = (pr, ms = 3000) =>
  Promise.race([pr, new Promise((_, rej) => setTimeout(() => rej(new Error("调用没有结束")), ms).unref())]);
const scopeOf = (m, id) => m.fibers.get(id).acc.find((u) => u.kind === "resource").handle;
const tool = (m) => m.contributions("tools").find((c) => c.name === "run");
// 起一个孙进程 (同一进程组, 不占管道), 把子进程与孙进程的 pid 写进文件 f; then 是之后要做的事
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "edsl-calls-"));
const pidFile = (n) => path.join(tmp, `${n}.pids`);
const forkGrandchild = (f, then) =>
  `const c=require("child_process").spawn(process.execPath,["-e","setInterval(()=>{},1e9)"],{stdio:"ignore"});` +
  `require("fs").writeFileSync(${JSON.stringify(f)},process.pid+" "+c.pid);${then}`;
async function readPids(f, ms = 3000) {
  for (const end = Date.now() + ms; Date.now() < end; await sleep(20))
    if (fs.existsSync(f)) { const s = fs.readFileSync(f, "utf8"); if (s.includes(" ")) return s.split(" ").map(Number); }
  throw new Error(`no ${f}`);
}

(async () => {
  const m = new Manager();
  const host = m.install(P.tools_host);
  let id = m.install(P.runner);
  m.settle();
  let c = scopeOf(m, id);

  await check("装上: 作用域已获取, 空的; 载荷还没有构造", () => {
    assert.strictEqual(c.active, 0);
    assert.strictEqual(c.signal.aborted, false);
    assert.strictEqual(run.made, 0);
    assert.strictEqual(m.resources().held.length, 1);
  });

  await check("一次调用: 短命子进程在调用的子作用域里, 调用结束即移出", async () => {
    const r = await tool(m).exec("process.stdout.write('ok');process.stderr.write('e')");
    assert.deepStrictEqual({ ...r }, { code: 0, signal: null, stdout: "ok", stderr: "e" });
    assert.strictEqual(run.made, 1);
    assert.strictEqual(c.active, 0);
  });

  await check("命令退出时留下的孙进程: 调用结束前就终止", async () => {
    const f = pidFile("leftover");
    const r = await tool(m).exec(forkGrandchild(f, "process.exit(0)"));
    assert.strictEqual(r.code, 0);
    const [, g] = await readPids(f);
    assert.ok(await gone(g), "孙进程还在");
    assert.strictEqual(c.active, 0);
  });

  await check("插件卸载时有在途调用: 先作废工具, 再关作用域; 在途的子进程与孙进程终止, 调用以 SIGKILL 结束", async () => {
    const f = pidFile("inflight");
    const exec = tool(m).exec;
    const call = exec(forkGrandchild(f, "setInterval(()=>{},1e9)"));
    const [pid, g] = await readPids(f);
    assert.strictEqual(c.active, 1); // 调用的子作用域
    m.dispose(id);
    let steps = 0;
    while (m.fibers.get(id).acc.length === 2) { m.step(id); assert.ok(++steps < 10); }
    // 撤到 put 为止: 工具已作废, 作用域还开着, 在途调用照跑
    assert.throws(() => exec("1"), /revoked/);
    assert.strictEqual(c.signal.aborted, false);
    assert.ok(alive(pid));
    m.settle();
    assert.strictEqual(c.signal.aborted, true);
    const r = await within(call);
    assert.strictEqual(r.code, null);
    assert.strictEqual(r.signal, "SIGKILL");
    assert.ok(await gone(pid));
    assert.ok(await gone(g), "孙进程还在");
    assert.deepStrictEqual(m.resources().held, []);
    assert.deepStrictEqual(m.resources().leaked, []);
  });

  await check("重启: 旧作用域关闭, 新作用域可用", async () => {
    id = m.install(P.runner);
    m.settle();
    const old = scopeOf(m, id);
    m.restart(id);
    m.settle();
    c = scopeOf(m, id);
    assert.notStrictEqual(c, old);
    assert.strictEqual(old.signal.aborted, true);
    assert.strictEqual((await tool(m).exec("process.stdout.write('again')")).stdout, "again");
    m.dispose(id);
    m.settle();
  });

  // ------------------------------------------------ 直接对作用域
  const clock = fakeClock();
  const restore = useClock(clock);
  const { acquire, release } = prims.calls;

  await check("计时器: 单次的到时即移出, 周期的随关闭清除; 提前释放", () => {
    const s = acquire();
    const calls = [];
    s.timeout(10, () => calls.push("once"));
    s.interval(5, () => calls.push("beat"));
    const t = s.timeout(100, () => calls.push("never"));
    assert.strictEqual(s.active, 3);
    clock.advance(10);
    assert.deepStrictEqual(calls, ["beat", "once", "beat"]);
    assert.strictEqual(s.active, 2);
    s.release(t);
    assert.strictEqual(s.active, 1);
    release(s);
    assert.strictEqual(clock.live(), 0);
    clock.advance(1000);
    assert.strictEqual(calls.length, 3);
  });

  await check("关闭之后: signal 已中止, 再获取即抛错, 再关闭无事", async () => {
    const s = acquire();
    let aborted = 0;
    s.signal.addEventListener("abort", () => aborted++);
    release(s);
    assert.strictEqual(aborted, 1);
    assert.throws(() => s.timeout(1, () => {}), /scope closed/);
    assert.throws(() => s.process(NODE, []), /scope closed/);
    await assert.rejects(s.within(async () => {}), /scope closed/);
    release(s);
  });

  await check("子作用域: 调用结束 (兑现或拒绝) 即关闭; 父作用域关闭时在途的子作用域一并关闭", async () => {
    const s = acquire();
    let k1;
    await s.within(async (k) => { k1 = k; k.interval(5, () => {}); });
    assert.strictEqual(k1.signal.aborted, true);
    let k2;
    await assert.rejects(s.within(async (k) => { k2 = k; k.interval(5, () => {}); throw new Error("boom"); }), /boom/);
    assert.strictEqual(k2.signal.aborted, true);
    assert.strictEqual(clock.live(), 0);
    let k3, go;
    const p = s.within((k) => { k3 = k; k.interval(5, () => {}); return new Promise((r) => (go = r)); });
    assert.strictEqual(s.active, 1);
    release(s);
    assert.strictEqual(k3.signal.aborted, true);
    assert.strictEqual(clock.live(), 0);
    go(42);
    assert.strictEqual(await p, 42);
  });

  await check("不经 within 直接起的进程: 退出即运行逆 (清理组里残余的孙进程) 并移出作用域, 不等作用域关闭", async () => {
    restore();
    const s = acquire();
    const f = pidFile("direct");
    const p = s.process(NODE, ["-e", forkGrandchild(f, "process.exit(0)")]);
    const [, g] = await readPids(f);
    await within(p.exited);
    await sleep(0);
    assert.strictEqual(s.active, 0);
    assert.ok(await gone(g), "孙进程还在");
    release(s);
  });

  await check("某一项释放失败: 其余照常释放, 关闭抛出汇总的错误 (撤销栈据此记为泄漏)", async () => {
    restore();
    const s = acquire();
    const a = s.process(NODE, ["-e", "setInterval(()=>{},1e9)"]);
    const b = s.process(NODE, ["-e", "setInterval(()=>{},1e9)"]);
    const kill = process.kill;
    process.kill = (pid, sig) => { if (pid === -a.pid) { const e = new Error("EPERM"); e.code = "EPERM"; throw e; } return kill(pid, sig); };
    try { assert.throws(() => release(s), /1 release\(s\) failed: EPERM/); } finally { process.kill = kill; }
    assert.ok(await gone(b.pid));
    assert.ok(alive(a.pid));
    process.kill(-a.pid, "SIGKILL");
    assert.ok(await gone(a.pid));
  });

  m.dispose(host);
  m.settle();
  fs.rmSync(tmp, { recursive: true, force: true });
  console.log(`${checks} checks passed`);
})().catch((e) => { console.error(e); process.exit(1); });
