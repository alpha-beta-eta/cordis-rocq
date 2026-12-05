"use strict";
// deep-view 改写的闭包载荷:从资源 (engine.cjs 记下的业务闭包) 取出原插件的处理器。只拿到参数
// (资源本身与名字),拿不到 ctx;闭包在调用期才构造 (I.lazy),卸载后由运行时作废。
//
//   listener  root event         原插件挂在 event 上的监听器
//   tool      part name field    原插件交给 tools.register 的定义 (defineTool 的结果) 里的 execute、render 或 presentationMeta
//   fetch     part path          原插件交给 connection.fetch.register 的路由的 fetch
// part 是子 fiber 的资源 (它把子 fiber 读到的服务放进 root 的假 ctx),闭包随它作废。
const factories = Object.freeze({
  listener: (root, event) => {
    const hit = root.listeners.find((l) => l.event === event);
    if (!hit) throw new Error(`deep-view: no listener on ${event}`);
    return hit.fn;
  },
  tool: (part, name, field) => {
    const def = part.rootRec.tools.find((d) => d.name === name);
    if (!def) throw new Error(`deep-view: no tool ${name}`);
    const fn = field === "execute" ? def.execute : def.output[field];
    if (typeof fn !== "function") throw new Error(`deep-view: tool ${name} has no ${field}`);
    return fn;
  },
  fetch: (part, p) => {
    const hit = part.rootRec.fetch.find((r) => r.path === p);
    if (!hit) throw new Error(`deep-view: no fetch route ${p}`);
    return hit.fetch;
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
