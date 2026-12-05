"use strict";
// skills-manager 改写的闭包载荷:从资源 (engine.cjs 记下的业务闭包) 取出原插件的处理器。只拿到参数 (资源本身与
// 名字),拿不到 ctx;闭包在调用期才构造 (I.lazy),卸载后由运行时作废。
//
//   listener  root event         原插件挂在 event 上的监听器 (tools/pre-execute 是中间件式, 原样转交全部参数)
//   tool      root name field    原插件交给 tools.register 的定义里的 execute、presentCall 或 output.render
//   route     root path          原插件交给 connection.fetch.register 的路由的 fetch
//   provider  root index         原插件交给 skills.registerProvider 的第 index 个 provider 工厂
const factories = Object.freeze({
  listener: (root, event) => {
    const hit = root.listeners.find((l) => l.event === event);
    if (!hit) throw new Error(`skills-manager: no listener on ${event}`);
    return hit.fn;
  },
  tool: (root, name, field) => {
    const def = root.tools.find((d) => d.name === name);
    if (!def) throw new Error(`skills-manager: no tool ${name}`);
    const fn = field === "execute" || field === "presentCall" ? def[field] : def.output[field];
    if (typeof fn !== "function") throw new Error(`skills-manager: tool ${name} has no ${field}`);
    return fn;
  },
  route: (root, p) => {
    const hit = root.routes.find((r) => r.path === p);
    if (!hit) throw new Error(`skills-manager: no route ${p}`);
    return hit.fetch;
  },
  provider: (root, i) => {
    const p = root.providers[i];
    if (typeof p !== "function") throw new Error(`skills-manager: no provider ${i}`);
    return p;
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
