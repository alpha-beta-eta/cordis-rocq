"use strict";
// dsh-agent-compare 改写的闭包载荷:从资源 (engine.cjs 记下的业务闭包) 取出原插件的处理器。只拿到参数
// (资源本身与名字),拿不到 ctx;闭包在调用期才构造 (I.lazy),卸载后由运行时作废。
//
//   listener  root event         原插件挂在 event 上的监听器 (中间件式, 原样转交全部参数)
//   tool      root name field    原插件交给 tools.register 的定义 (defineTool 的结果) 里的 execute 或 output.render
//   command   sub name           原插件在 commands 的 inject 回调里登记的命令的 handler
//   route     sub path           原插件在 webServer+connection 的 inject 回调里登记的路由的 handler
// sub 是命令或路由子 fiber 的资源 (它在子 fiber 的视图里重放 inject 回调),闭包随它作废。
const factories = Object.freeze({
  listener: (root, event) => {
    const hit = root.listeners.find((l) => l.event === event);
    if (!hit) throw new Error(`agent-compare: no listener on ${event}`);
    return hit.fn;
  },
  tool: (root, name, field) => {
    const def = root.tools.find((d) => d.name === name);
    if (!def) throw new Error(`agent-compare: no tool ${name}`);
    const fn = field === "execute" ? def.execute : def.output[field];
    if (typeof fn !== "function") throw new Error(`agent-compare: tool ${name} has no ${field}`);
    return fn;
  },
  command: (sub, name) => {
    const hit = sub.commands.find((c) => c.name === name);
    if (!hit) throw new Error(`agent-compare: no command ${name}`);
    return hit.handler;
  },
  route: (sub, p) => {
    const hit = sub.routes.find((r) => r.path === p);
    if (!hit) throw new Error(`agent-compare: no route ${p}`);
    return hit.handler;
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
