"use strict";
// whale 的资源:业务逻辑原样取自发布包 dsh-whale-widget@0.4.2 (MIT, MeteorNOX),不复制、不改动。
//
// 原插件的 apply 本身就是生命周期代码:它在 root 上登记 index-inject 监听器,再 root.inject 三个服务,
// 在回调里登记 4 个监听器、26 条路由、一个 tapIndex,最后用一个 ctx.effect 统一撤销。这里把它放在一个
// 只记录的假 ctx 上运行:登记一律只记下来(返回空的 disposer),真正的登记由 EDSL 程序(../../racket/dsh.rkt,
// 生成到 out/racket/dsh.js)经端口逐项完成。记录下来的只是业务闭包与它们共享的状态,生命周期全归 EDSL。
// 两个资源各有一个入口文件(root.cjs、core.cjs),程序按路径引用。
//
// 原插件在模块顶层把 dns 解析序改成 ipv4first,卸载后不恢复(checker B 类)。这一项不在这里:程序在 root 之前
// 往层目标 dnsOrder 加一层 ipv4first(docs/extensions/LAYERS.md),所有者在第一层到来时记下原值,最后一层撤掉时写回。
// 原插件模块顶层那一次设置是外人的写:所有者已经装上时(别的插件的层先到),它会把实际值改掉,所有者记为漂移、
// 从此不再写(真实宿主上 L4 的第一次运行即如此)。所以 import 原插件时把解析序原样还回去:import 是 acquire 的一部分,
// 它在 dns 上的效应已经由那一层表达,这里只去掉它的覆盖式副本。require 有缓存,模块顶层只运行一次。
//   root   import 原插件,在假 root 上运行 apply:记下 root 上的监听器(index-inject 行)。
//   core   自己再在假 root 上运行一次 apply,取 root.inject 的回调,再用宿主服务在假 ctx 上运行回调:记下路由、
//          监听器、tapIndex 与 ctx.effect 的清理(清理里有原插件自己的计时器)。spawn 不能带参数,所以内层
//          不从外层拿 root 的记录,而是自己跑一遍 root 部分(那部分只做登记,记下即可)。
//          记下的路由、事件必须与程序声明的逐项相同,否则获取失败,以免原插件换了版本而程序还按旧的清单登记。
//          release 运行记下的清理。

const path = require("path");
const dnsMod = require("dns");

// payload-lint-allow global: 只用来定位原插件的发布包 (测试配置), 不写
const original = () => process.env.WHALE_ORIG
  ?? path.join(process.env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "dsh-whale-widget", "0.4.2", "package", "lib", "index.js"); // payload-lint-allow global: 同上

const noop = () => {};
const add = (m, k, v) => { if (!m.has(k)) m.set(k, []); m.get(k).push(v); };
const effect = (cleanups) => (f) => {
  const d = f();
  if (typeof d === "function") cleanups.push(d);
  return noop;
};
function runCleanups(cleanups) {
  for (const d of [...cleanups].reverse()) d();
}
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`whale ${what} differ from the program: got ${got.join(" ")}`);
}

// 在假 root 上运行原插件的 apply
function runRoot() {
  const order = dnsMod.getDefaultResultOrder();
  const mod = require(original()); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
  dnsMod.setDefaultResultOrder(order); // 去掉原插件模块顶层对 dns 的覆盖 (见文件头)
  const plugin = mod.default ?? mod;
  const rec = { listeners: new Map(), cleanups: [], injects: [] };
  plugin.apply({
    on(ev, fn) { add(rec.listeners, ev, fn); return noop; },
    effect: effect(rec.cleanups),
    inject(deps, cb) { rec.injects.push({ deps, cb }); return noop; },
  });
  if (rec.injects.length !== 1) throw new Error(`whale: expected one root.inject, got ${rec.injects.length}`);
  return rec;
}

const root = Object.freeze({
  acquire(events) {
    const rec = runRoot();
    same("root events", [...rec.listeners.keys()], events);
    return rec;
  },
  release(rec) { runCleanups(rec.cleanups); },
});

const core = Object.freeze({
  acquire(services, paths, events) {
    const rootRec = runRoot();
    const rec = { routes: new Map(), taps: [], listeners: new Map(), cleanups: rootRec.cleanups };
    const ctx = {
      ...services,
      get: (name) => services[name] ?? undefined,
      webServer: {
        register(route) {
          if (route.kind !== "exact") throw new Error(`whale: unexpected route kind ${route.kind}`);
          if (rec.routes.has(route.path)) throw new Error(`whale: duplicate route ${route.path}`);
          rec.routes.set(route.path, route.handler);
          return noop;
        },
        tapIndex(fn) { rec.taps.push(fn); return noop; },
      },
      on(ev, fn) { add(rec.listeners, ev, fn); return noop; },
      effect: effect(rec.cleanups),
    };
    rootRec.injects[0].cb(ctx);
    same("routes", [...rec.routes.keys()], paths);
    same("events", [...rec.listeners.keys()], events);
    if (rec.taps.length !== 1) throw new Error(`whale: expected one tapIndex, got ${rec.taps.length}`);
    return rec;
  },
  release(rec) { runCleanups(rec.cleanups); },
});

module.exports = { root, core };
