"use strict";
// 教程 (../TUTORIAL.md) 的运行脚本: 在 runtime/rt.js 上逐节运行 tutorial.rkt 生成的插件, 每一步都断言.
// 用法 (edsl/ 下): node tutorial/run.js out/racket/tutorial.js

const path = require("path");
const assert = require("assert");
const { Manager } = require("../runtime/rt.js");

const P = require(path.resolve(process.argv[2] ?? "out/racket/tutorial.js"));

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

// 宿主一侧: 按名字找 tools 上的一份贡献 (同名的取优先级最高的, 本教程里没有同名)
function tool(m, name) {
  const C = m.contributions("tools") ?? [];
  return C.find((c) => c.name === name);
}
function names(m) { return (m.contributions("tools") ?? []).map((c) => c.name).sort(); }

// ---- 第 1 节: 第一个插件
{
  const m = new Manager();
  m.install(P.tools_host);
  const hello = m.install(P.hello);
  m.settle();
  check("1. hello 登记了工具 hello", () => assert.deepStrictEqual(names(m), ["hello"]));
  const exec = tool(m, "hello").exec;
  check("1. 宿主调用工具时才构造载荷", () => assert.strictEqual(exec("world"), "Hello, world!"));
  m.dispose(hello);
  m.settle();
  check("1. 卸载 hello: 工具撤掉", () => assert.deepStrictEqual(names(m), []));
  check("1. 卸载 hello: 宿主留着的闭包也作废", () => assert.throws(() => exec("world"), /revoked/));
}

// ---- 第 2 节: 依赖与分支
{
  const m = new Manager();
  m.install(P.tools_host);
  m.install(P.greeter);
  m.settle();
  check("2. 没有 settings: greeter 照样加载, 走缺席的分支", () => assert.strictEqual(tool(m, "greet").exec("Ann"), "Hello, Ann!"));
  const s = m.install(P.settings);
  m.settle();
  check("2. settings 来了: greeter 重新加载, 走在场的分支", () => assert.strictEqual(tool(m, "greet").exec("Ann"), "Hi, Ann!"));
  m.dispose(s);
  m.settle();
  check("2. settings 走了: greeter 再次重新加载", () => assert.strictEqual(tool(m, "greet").exec("Ann"), "Hello, Ann!"));
  check("2. 重新加载不留旧的登记: 始终只有一个 greet", () => assert.deepStrictEqual(names(m), ["greet"]));
}

// ---- 第 3 节: 资源、私有键与子插件
{
  const m = new Manager();
  m.install(P.tools_host);
  const j = m.install(P.journal);
  m.settle();
  check("3. journal 的子插件登记了 write 与 list", () => assert.deepStrictEqual(names(m), ["list", "write"]));
  const write = tool(m, "write").exec, list = tool(m, "list").exec;
  write("buy milk");
  check("3. 两个工具共用同一份资源", () => {
    assert.strictEqual(write("call Bob"), "diary: 2 notes");
    assert.strictEqual(list(), "buy milk\ncall Bob");
  });
  check("3. 资源由 journal 的 fiber 持有", () => assert.strictEqual(m.resources().held.length, 1));
  m.dispose(j);
  m.settle();
  check("3. 卸载 journal: 工具撤掉, 资源释放, 没有泄漏", () => {
    assert.deepStrictEqual(names(m), []);
    const r = m.resources();
    assert.deepStrictEqual([r.held.length, r.released.length, r.leaked.length], [0, 1, 0]);
  });
  check("3. 卸载以后旧闭包调不到", () => assert.throws(() => write("x"), /revoked/));
  check("3. book 是私有的: 别的插件读不到", () => {
    const m2 = new Manager();
    m2.install(P.tools_host);
    const orphan = m2.install(P.journal_tools); // 直接装子插件: 没有祖先私有地提供 book
    m2.settle();
    assert.strictEqual(m2.why(orphan).status, "blocked");
    assert.match(m2.explain(orphan), /needs private book: no fiber provides it/);
  });
}
{
  const m = new Manager();
  m.install(P.tools_host);
  const n = m.install(P.notebook);
  m.settle();
  const jot = tool(m, "jot").exec;
  check("3. notebook 的块里两个工具共用外层的资源", () => {
    assert.strictEqual(jot("buy milk"), "notebook: 1 notes");
    assert.strictEqual(tool(m, "jotted").exec(), "buy milk");
  });
  check("3. 块是名叫 notebook/tools 的子插件, 在自己的 fiber 里", () =>
    assert.deepStrictEqual([...m.fibers.values()].filter((f) => !f.disposed).map((f) => f.plugin.name).sort(), ["notebook", "notebook/tools", "tools-host"]));
  m.dispose(n);
  m.settle();
  check("3. 卸载 notebook: 与 journal 一样什么也不剩", () => {
    assert.deepStrictEqual(names(m), []);
    const r = m.resources();
    assert.deepStrictEqual([r.held.length, r.released.length, r.leaked.length], [0, 1, 0]);
    assert.throws(() => jot("x"), /revoked/);
  });
}

// ---- 第 4 节: 事件
{
  const m = new Manager();
  m.install(P.tools_host);
  m.install(P.relay);
  const r = m.install(P.reminder);
  m.settle();
  m.emit("note/added", { title: "milk" });
  m.settle();
  m.emit("note/added", { title: "rent" });
  m.settle();
  check("4. 宿主的事件经 relay 转发, reminder 每次起一个反应子 fiber", () => assert.deepStrictEqual(names(m), ["milk", "rent"]));
  check("4. 反应登记的工具照常可用", () => assert.strictEqual(tool(m, "milk").exec("you"), "Remember, you!"));
  m.dispose(r);
  m.settle();
  check("4. 卸载 reminder: 反应的效应一并撤掉", () => assert.deepStrictEqual(names(m), []));
}

// ---- 第 5 节: 外部世界与持久数据
{
  let motd = { enabled: true, text: "Good morning" };
  const m = new Manager({ world: (who, req) => (req.key === "motd" ? motd : undefined) });
  m.install(P.tools_host);
  m.install(P.motd);
  m.settle();
  check("5. motd 按外部世界的回答登记工具", () => assert.strictEqual(tool(m, "motd").exec("Ann"), "Good morning, Ann!"));
  motd = { enabled: false, text: "" };
  m.settle();
  check("5. 世界变了但没有 reconfigure: 回答是记住的, 什么也不动", () => assert.ok(tool(m, "motd")));
  check("5. reconfigure 重新问一遍, 只重载回答变了的组件", () => assert.deepStrictEqual(m.reconfigure(), ["motd"]));
  m.settle();
  check("5. 新回答下 motd 不登记工具", () => assert.strictEqual(tool(m, "motd"), undefined));

  const c = m.install(P.counter);
  m.settle();
  check("5. counter 冷启动时取默认值", () => assert.strictEqual(tool(m, "count").exec(), "count = 0"));
  m.emit("count/set", { n: 3 });
  m.settle();
  check("5. 写数据即重启: 新的一段生命读到新数据", () => {
    assert.strictEqual(tool(m, "count").exec(), "count = 3");
    assert.deepStrictEqual(m.dataOf(c), { count: 3 });
  });
  m.emit("count/set", { n: "three" });
  m.settle();
  check("5. 不合类型的写被丢掉, 插件不动", () => assert.strictEqual(tool(m, "count").exec(), "count = 3"));
}

// ---- 第 6 节: 合流 (随机调度到达同一终态)
check("6. 200 个随机的安装顺序与调度到达同一终态", () => {
  const all = ["tools_host", "hello", "settings", "greeter", "journal", "notebook", "relay", "reminder"];
  let first = null;
  for (let seed = 1; seed <= 200; seed++) {
    const order = [...all];
    let s = seed;
    for (let i = order.length - 1; i > 0; i--) {
      s = (s * 1103515245 + 12345) % 2147483648;
      const k = s % (i + 1);
      [order[i], order[k]] = [order[k], order[i]];
    }
    const m = new Manager();
    // 有的安装之后先走到静止, 有的接着装下一个, 调度也随种子而变
    order.forEach((n, i) => { m.install(P[n]); if ((seed >> i) & 1) m.settle({ seed: seed * 31 + i }); });
    m.settle({ seed });
    m.emit("note/added", { title: "milk" });
    m.settle({ seed });
    const snap = m.snapshot();
    if (first === null) first = snap; else assert.strictEqual(snap, first);
  }
});

console.log(`# ${checks} checks passed`);
