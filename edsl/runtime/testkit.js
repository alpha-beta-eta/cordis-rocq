"use strict";
// testkit.js — 给插件作者的测试工具 (edsl/REFERENCE.md 9.5): 真实的 Cordis 上一个只有桩服务的宿主。
//
//   const h = createHost({ services: ["tools"] });
//   const p = await h.install(plugin, config);   // 等到静止才返回
//   await h.call("my_tool", { … });
//   await h.close();                              // 卸载, 并断言什么也没留下
//   await lifecycle(plugin, { services: ["tools", "webServer"], config });  // 通用的生命周期检查
//
// 用哪份 Cordis 由适配层认 (cordis.js 的 cordisProfile): 从测试脚本所在的项目解析 @deepseek-ai/cordis 或 cordis, 不在版本表里就拒绝。
// 桩只做登记、撤销、重名即抛错这几件事, 照 dsh 0.3.0-rc.4 的服务; 参数校验、权限、agent 作用域都没有, 所以它代替不了真实宿主上的测试。

const assert = require("node:assert");
const http = require("node:http");
const { cordisProfile, resources, usePatient } = require("./cordis.js");

const profile = cordisProfile();
const GEN = profile.generation;
const DSH = GEN === "dsh-4.2" || GEN === "dsh-4.3"; // dsh 带的 Cordis, 两代的内部形状相同
// 裸的 fork 核心上打开 dsh 宿主剖面 (dsh-fork.js); 要在插件 toCordis 之前, 所以本模块要先于插件加载
if (GEN === "fork-rc16") usePatient(true);
const NUM = ["PENDING", "LOADING", "ACTIVE", "FAILED", "DISPOSED", "UNLOADING"];
const stateOf = (f) => (typeof f.state === "number" ? NUM[f.state] : f.state);
const gone = (f) => (DSH ? f.uid === null : f.isDisposed);
const reasonOf = (f) => (DSH ? f._error : f._failure?.reason) ?? null;
const nameOf = (f) => f.runtime?.name ?? f.name ?? "?";

const turn = () => new Promise((r) => setImmediate(r));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
// 载荷绕开运行时开的东西, 运行时看不见, 从 Node 数: 文件监视、子进程、监听的端口
const HANDLES = ["FSEventWrap", "ProcessWrap", "TCPServerWrap"];
const handles = () => { const xs = process.getActiveResourcesInfo(); return Object.fromEntries(HANDLES.map((h) => [h, xs.filter((x) => x === h).length])); };

// 一张登记表: 重名抛错, 交回撤销
function table(what) {
  const m = new Map();
  return {
    m,
    add(key, value) {
      if (m.has(key)) throw new Error(`${what} ${key} is already registered`);
      m.set(key, value);
      return () => { if (m.get(key) === value) m.delete(key); };
    },
  };
}

const STUBS = {
  tools(h) {
    const t = table("tool"), guards = table("guard");
    let n = 0;
    const changed = (off) => { h.root.emit("tools/change"); return () => { off(); h.root.emit("tools/change"); }; };
    return {
      value: { register: (def) => changed(t.add(def.name, def)), guard: (g) => guards.add(`#${n++}`, g), getAll: () => [...t.m.values()] },
      tables: { tools: t.m, guards: guards.m },
    };
  },
  webServer() {
    const routes = table("route"), upgrades = table("upgrade"), taps = table("tapIndex");
    let n = 0;
    return {
      value: {
        register: (r) => routes.add(`${r.kind ?? "exact"} ${r.path}`, r),
        registerUpgrade: (r) => upgrades.add(r.path, r),
        tapIndex: (f) => taps.add(`#${n++}`, f),
      },
      tables: { routes: routes.m, upgrades: upgrades.m, taps: taps.m },
    };
  },
  commands() {
    const t = table("command");
    return { value: { register: (def) => t.add(def.name, def) }, tables: { commands: t.m } };
  },
  systemPrompt() {
    const s = table("section"), c = table("context");
    return { value: { section: (d) => s.add(d.name, d), context: (d) => c.add(d.name, d), getSectionOrder: () => 0 }, tables: { sections: s.m, contexts: c.m } };
  },
};

// services: 一开始就在的服务, 名字 (用上面的桩) 组成的数组
function createHost({ services = [], timeout = 10000 } = {}) {
  const { Context } = require(profile.entry);
  const root = new Context();
  if (GEN === "fork-rc16") require("./dsh-fork.js").dshCompat(root);
  const fibers = new Set(), stubs = new Map(), up = new Map(), entries = new Set();
  root.on(DSH ? "internal/plugin" : "internal/fiber", (f) => { fibers.add(f); });
  const before = { held: new Set(resources.held), leaked: resources.leaked.length, handles: handles() };

  const until = async (cond, what = "condition", ms = timeout) => {
    for (const end = Date.now() + ms; ;) {
      const v = await cond();
      if (v) return v;
      if (Date.now() > end) throw new Error(`timed out after ${ms} ms: ${what}`);
      await sleep(10);
    }
  };
  // 静止: 隔几轮事件循环连看两次, 没有 fiber 在加载或卸载
  const settle = async () => {
    const end = Date.now() + timeout;
    for (let quiet = 0, round = 0; quiet < 2; round++) {
      for (let i = 0; i < 5; i++) await turn();
      for (const f of fibers) if (gone(f) && !f.inertia) fibers.delete(f);
      const busy = [...fibers].filter((f) => f.inertia);
      quiet = busy.length ? 0 : quiet + 1;
      if (busy.length && Date.now() > end) throw new Error(`did not settle in ${timeout} ms: ${busy.map((f) => `${nameOf(f)} (${stateOf(f)})`).join(", ")}`);
      if (round > 50) await sleep(5); // 在等真的 I/O
    }
  };

  const h = {
    root, settle, until,
    // 换上自己写的桩: value 是服务对象; tables 是名字 -> Map, 用来看登记了什么
    stub(name, value, tables = {}) { assert.ok(!up.has(name), `service ${name} is running`); stubs.set(name, { value, tables }); },
    async start(...names) { for (const n of names) startNow(n); await settle(); },
    async stop(...names) {
      for (const n of names) { const f = up.get(n); assert.ok(f, `service ${n} is not running`); up.delete(n); f.dispose(); }
      await settle();
    },
    async restart(name) { await h.stop(name); await h.start(name); },
    async install(plugin, config) {
      const fiber = root.plugin(plugin, config);
      fibers.add(fiber);
      const entry = {
        fiber,
        get state() { return gone(fiber) ? "DISPOSED" : stateOf(fiber); },
        get failure() { return reasonOf(fiber); },
        // 新配置让插件失败时 Cordis 也拒绝 update 的 promise: 那已经记在 failure 里, 这里不再抛
        async update(next) {
          let err = null;
          try { await fiber.update(next); } catch (e) { err = e; }
          await settle();
          if (err && !reasonOf(fiber)) throw err;
        },
        async dispose() { entries.delete(entry); fiber.dispose(); await settle(); },
      };
      entries.add(entry);
      await settle();
      return entry;
    },
    async emit(event, ...args) { root.emit(event, ...args); await settle(); },
    // 登记了什么: 表名 -> 排好序的名字, 空表不列
    registered() {
      const out = {};
      for (const { tables } of stubs.values()) for (const [k, m] of Object.entries(tables)) if (m.size) out[k] = [...m.keys()].sort();
      return out;
    },
    // 没装好的 fiber: 失败的与还在等的
    problems: () => [...fibers].filter((f) => !gone(f) && ["FAILED", "PENDING"].includes(stateOf(f)))
      .map((f) => ({ name: nameOf(f), state: stateOf(f), failure: reasonOf(f) })),
    tool(name) { const t = stubs.get("tools")?.tables.tools.get(name); assert.ok(t, `no tool ${name}`); return t; },
    call: async (name, args = {}, ctx = {}) => h.tool(name).execute(args, ctx),
    // 真的发一次 HTTP 请求: 起一个只活这一次的本机服务器, 交给登记的路由
    async request(url, init) {
      const routes = [...(stubs.get("webServer")?.tables.routes.values() ?? [])];
      const { pathname } = new URL(url, "http://localhost");
      const kind = (r) => r.kind ?? "exact";
      const hit = routes.find((r) => kind(r) === "exact" && r.path === pathname)
        ?? routes.filter((r) => kind(r) === "prefix" && (pathname === r.path || pathname.startsWith(r.path.replace(/\/?$/, "/")))).sort((a, b) => b.path.length - a.path.length)[0];
      assert.ok(hit, `no route for ${pathname}`);
      const server = http.createServer(async (req, res) => { try { await hit.handler(req, res); } catch (e) { res.statusCode = 500; res.end(String(e?.stack ?? e)); } });
      await new Promise((r) => server.listen(0, "127.0.0.1", r));
      try {
        const res = await fetch(new URL(url, `http://127.0.0.1:${server.address().port}`), init);
        return { status: res.status, headers: res.headers, body: await res.text() };
      } finally { server.closeAllConnections(); await new Promise((r) => server.close(r)); }
    },
    // 断言现在什么也没留下: 登记、运行时记着的资源、释放失败的、绕开运行时开的
    async clean() {
      assert.deepStrictEqual(h.registered(), {}, "registrations left behind");
      const held = [...resources.held].filter((x) => !before.held.has(x));
      assert.strictEqual(held.length, 0, `${held.length} resources still held`);
      const leaked = resources.leaked.slice(before.leaked);
      assert.strictEqual(leaked.length, 0, `resources whose release failed: ${leaked.map((x) => `${x.who}: ${x.why}`).join("; ")}`);
      const left = () => HANDLES.filter((k) => handles()[k] > before.handles[k]);
      for (let i = 0; i < 100 && left().length; i++) await sleep(20); // 操作系统一侧的关闭是异步的
      assert.deepStrictEqual(left(), [], "still open in this process, not released by the plugin");
    },
    async close() {
      for (const e of [...entries]) await e.dispose();
      await h.clean();
      await h.stop(...up.keys());
    },
  };
  function startNow(name) {
    assert.ok(!up.has(name), `service ${name} is already running`);
    if (!stubs.has(name)) {
      assert.ok(Object.hasOwn(STUBS, name), `no stub for service ${name} (built in: ${Object.keys(STUBS).join(", ")}); give one with stub(name, value)`);
      stubs.set(name, STUBS[name](h));
    }
    const { value } = stubs.get(name);
    up.set(name, root.plugin({ name: `stub:${name}`, apply: (ctx) => { ctx.provide(name, value); } }));
  }
  for (const n of services) startNow(n);
  return h;
}

// 通用的生命周期检查。services 是插件用到的服务 (都在时插件应当完全装好); config 可以是交回配置的函数, 每次安装调一次;
// setup(h) 在每个新宿主上先跑, 用来换桩。查的是:
//   装上以后没有失败的; 卸载不留东西; 再装一次登记的相同; 每个服务停了再起, 登记的恢复原样; 服务晚于插件到、按相反次序到, 结果都一样
async function lifecycle(plugin, { services = [], config, setup, timeout } = {}) {
  const conf = () => (typeof config === "function" ? config() : config);
  const host = () => { const h = createHost({ timeout }); setup?.(h); return h; };
  const done = [];
  let expected;
  const same = (h, p, what) => {
    const failed = h.problems().filter((x) => x.state === "FAILED");
    assert.deepStrictEqual(failed.map((x) => `${x.name}: ${String(x.failure?.message ?? x.failure)}`), [], `${what}: failed fibers`);
    assert.strictEqual(p.state, "ACTIVE", `${what}: the plugin is ${p.state}`);
    if (expected) assert.deepStrictEqual(h.registered(), expected, `${what}: the registrations differ`);
  };
  const step = async (what, f) => {
    const h = host();
    try { await f(h, what); await h.close(); } catch (e) { throw new Error(`lifecycle: ${what}: ${e.message}`, { cause: e }); }
    done.push(what);
  };
  await step("install, dispose, install again", async (h, what) => {
    await h.start(...services);
    const p = await h.install(plugin, conf());
    same(h, p, what);
    expected = h.registered();
    await p.dispose();
    await h.clean();
    same(h, await h.install(plugin, conf()), what);
  });
  for (const s of services) await step(`restart ${s}`, async (h, what) => {
    await h.start(...services);
    const p = await h.install(plugin, conf());
    await h.restart(s);
    same(h, p, what);
  });
  for (const [what0, order] of [["services arrive after the plugin", services], ["services arrive in reverse", [...services].reverse()]]) await step(what0, async (h, what) => {
    const p = await h.install(plugin, conf());
    for (const s of order) await h.start(s);
    same(h, p, what);
  });
  return { checks: done, registered: expected };
}

module.exports = { createHost, lifecycle };
