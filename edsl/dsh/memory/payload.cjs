"use strict";
// dsh-prime-memory 改写的闭包载荷:从资源取出原插件生成的东西。只拿到参数 (资源本身与冻结的值),拿不到 ctx;闭包在调用期才
// 构造 (I.lazy),卸载后由运行时作废。
//
//   tool        root name        交出原插件登记的工具定义 (整个对象,原样;封印组解封时是它最近一次登记的那个)
//   listener    root tag event   原插件在根 ctx 上挂的监听器 (按功能打的标签,见 engine.cjs 的 expected)
//   route       root kind path   原插件登记的路由处理器
//   definition  part             inject 回调登记的那一个定义 (命令或会话投影,原样)

const factories = Object.freeze({
  tool: (root, name) => () => {
    const def = root.tools.get(name);
    if (!def) throw new Error(`dsh-prime-memory: no tool ${name}`);
    return def;
  },
  listener: (root, tag, event) => {
    const hit = root.listeners.find((l) => l.tag === tag && l.event === event);
    if (!hit) throw new Error(`dsh-prime-memory: no ${tag} listener on ${event}`);
    return hit.fn;
  },
  route: (root, kind, p) => {
    const hit = root.routes.find((r) => (r.kind ?? "exact") === kind && r.path === p);
    if (!hit) throw new Error(`dsh-prime-memory: no route ${kind} ${p}`);
    return hit.handler;
  },
  definition: (part) => {
    const def = part.registered[0];
    return () => def;
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
