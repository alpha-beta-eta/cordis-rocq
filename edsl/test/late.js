"use strict";
// 用法: node test/late.js out/racket/late.js
// 调用期读取 (#:late, edsl/PARTS.md 第 3 节) 在 runtime/rt.js 上: racket/parts/late.rkt 的 caller, 与直接对原语 cell、cell-set 的检查.
// 端口在这里是普通的键, 由下面手写的提供者给出; 端口是全局的, 不经父插件的选择 (kSub), 所以用不分作用域的模式.

const assert = require("assert");
const path = require("path");
const { I, Manager, handle, prim, seal, withCrash } = require("../runtime/rt.js");
const { caller } = require(path.resolve(process.argv[2]));
const { log } = require("../payload/late.cjs");

const GLOBAL = { keys: "core" };
let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

const provider = (key, value) => ({
  name: `p-${key}`, inject: [], local: [], optional: [], provide: [key], exports: { [key]: 0 },
  *body() { yield I.provide(key, value); },
});
class Llm { constructor(n) { this.n = n; } }
const llm = (n) => ({ who: n });
const byName = (m, n) => [...m.fibers.values()].filter((f) => f.plugin.name === n && !f.disposed);
const phase = (m, n) => byName(m, n).map((f) => f.phase).join();
const tool = (m) => m.contributions("tools")?.[0];
const recs = (n) => log.filter((r) => r.name === n);
const last = (n) => recs(n).at(-1);

// 随机安排: 五个插件的安装次序与每次安装后走多远都随机
const rng = (seed) => () => (seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648;
function shuffle(xs, r) { const a = [...xs]; for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; }

check("加载期间一律取不到, 装好以后取得到, 与 llm 来得早晚无关 (200 个随机次序)", () => {
  for (let seed = 1; seed <= 200; seed++) {
    log.length = 0;
    const m = new Manager(GLOBAL), r = rng(seed);
    const ps = shuffle([provider("config", {}), provider("tools", {}), provider("llm", llm("a")), provider("commands", { c: 1 }), caller], r);
    for (const p of ps) { m.install(p); if (r() < 0.5) m.settle({ seed }); }
    m.settle({ seed });
    for (const n of ["outer", "tool", "own"]) {
      assert.strictEqual(recs(n).length, 1, `seed ${seed}: ${n}`);
      assert.strictEqual(last(n).atAcquire, undefined, `seed ${seed}: ${n}`);
      assert.strictEqual(last(n).refs.llm.get().who, "a", `seed ${seed}: ${n}`);
    }
    assert.strictEqual(last("outer").refs.commands[0].get().c, 1);
    assert.strictEqual(tool(m).execute().who, "a");
    assert.strictEqual(phase(m, "caller/late-llm"), "active");
  }
});

function setup() {
  log.length = 0;
  const m = new Manager(GLOBAL);
  const at = {};
  for (const [k, v] of [["config", {}], ["tools", {}], ["commands", {}]]) at[k] = m.install(provider(k, v));
  at.caller = m.install(caller);
  m.settle();
  return { m, at };
}

check("缺 llm 照样加载: get() 是 undefined, 转发对象抛 unavailable; 来了、换了、走了都不重载", () => {
  const { m, at } = setup();
  assert.strictEqual(phase(m, "caller"), "active");
  assert.strictEqual(phase(m, "caller/tool"), "active");
  assert.strictEqual(phase(m, "caller/late-llm"), "inactive");
  const ref = last("outer").refs.llm, fwd = ref.forward();
  assert.strictEqual(ref.get(), undefined);
  assert.throws(() => fwd.who, /unavailable/);
  assert.strictEqual("who" in fwd, false);
  for (const n of ["a", "b"]) {
    const id = m.install(provider("llm", llm(n)));
    m.settle();
    assert.strictEqual(ref.get().who, n);
    assert.strictEqual(fwd.who, n);
    assert.strictEqual(tool(m).execute().who, n);
    m.dispose(id);
    m.settle();
    assert.strictEqual(ref.get(), undefined);
  }
  assert.deepStrictEqual(log.map((r) => r.name), ["outer", "tool", "own"], "谁也没有重载");
  m.dispose(at.caller);
  m.settle();
  for (const r of log) { assert.strictEqual(r.live, false); assert.strictEqual(r.atRelease, undefined); }
  assert.strictEqual(ref.get(), undefined);
});

check("块捕获的引用归块: 外层早已 Active 时块重新加载, 它的 acquire 仍取不到", () => {
  const { m, at } = setup();
  m.install(provider("llm", llm("a")));
  m.settle();
  m.dispose(at.tools);
  m.settle();
  assert.strictEqual(phase(m, "caller/tool"), "inactive");
  assert.strictEqual(last("outer").refs.llm.get().who, "a", "外层的引用不受影响");
  m.install(provider("tools", {}));
  m.settle();
  assert.strictEqual(recs("tool").length, 2);
  assert.strictEqual(last("tool").atAcquire, undefined);
  assert.strictEqual(last("tool").refs.llm.get().who, "a");
  assert.strictEqual(recs("tool")[0].refs.llm.get(), undefined, "旧的视图已经释放");
});

// 原语自己
const cell = prim("cell"), set = prim("cell-set");
let active = true;
const own = (f, a = () => active) => withCrash(() => {}, f, a);
check("cell-set: 占着时再放被拒, 不覆盖; 释放只清掉自己放的; 视图与别的东西放不进去", () => {
  const c = own(() => cell.acquire());
  const h = set.acquire(c, llm("a"));
  assert.throws(() => set.acquire(c, llm("b")), /already set/);
  set.release(h);
  const h2 = set.acquire(c, llm("b"));
  set.release(h); // 早先那一次的释放动不了现在的
  assert.strictEqual(c.get().who, "b");
  const v = own(() => cell.acquire(c));
  assert.throws(() => set.acquire(v, llm("c")), /not a cell/);
  assert.throws(() => set.acquire({}, llm("c")), /not a cell/);
  assert.throws(() => set.acquire(c, null), /no service/);
  assert.throws(() => own(() => cell.acquire({ get() {} })), /not a call-time reference/);
  assert.throws(() => cell.acquire(), /owning fiber/);
  cell.release(c);
  assert.strictEqual(v.get(), undefined);
  assert.throws(() => set.acquire(c, llm("d")), /released/);
  set.release(h2);
});
check("引用的内容是常量, seal 原样保留; 转发对象上的方法以服务为 this, 打印与 await 不算用服务", () => {
  const c = own(() => cell.acquire());
  const before = [c.get, c.forward, Object.keys(c).join()];
  const s = new Llm(7); s.read = function () { return this.n; };
  assert.strictEqual(handle(c, cell), c, "引用自己就是句柄");
  assert.strictEqual(seal({ c }, { revoked: true }).c, c);
  assert.strictEqual(c.forward().then, undefined);
  set.acquire(c, s);
  assert.deepStrictEqual([c.get, c.forward, Object.keys(c).join()], before);
  assert.strictEqual(c.forward().read(), 7);
  assert.strictEqual(c.get(), s, "交出的就是服务本身");
  assert.throws(() => { "use strict"; c.forward().n = 1; }, TypeError);
  active = false;
  assert.strictEqual(c.get(), undefined);
  active = true;
});
console.log(`${checks} checks passed`);
