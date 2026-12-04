"use strict";
// dsh-context 改写的闭包载荷:从资源 (engine.cjs 记下的业务闭包) 取出原插件的处理器与定义。只拿到参数
// (资源本身与名字),拿不到 ctx;闭包在调用期才构造 (I.lazy),卸载后由运行时作废。
//
//   route       part path        原插件 path 上那条 POST 路由的 fetch
//   section     part name        原插件提示段 name 的定义 (thunk:端口在 put 时调用它)
//   projection  root key         原插件投影 key 的定义 (thunk,同上)
//   handle      root key         宿主交回的投影句柄:兑现原插件 register 拿到的那个 promise
//   listener    root event i     原插件第 i 个挂在 event 上的监听器
const factories = Object.freeze({
  route: (part, p) => {
    const r = part.routes.get(p);
    if (!r) throw new Error(`dsh-context: no route ${p}`);
    return r.fetch;
  },
  section: (part, name) => () => part.sections.get(name),
  projection: (root, key) => () => root.projections.get(key),
  handle: (root, key) => (h) => root.handles.get(key)?.resolve(h),
  listener: (root, event, i) => {
    const hits = root.listeners.filter((l) => l.event === event);
    if (!hits[i]) throw new Error(`dsh-context: no listener ${i} on ${event}`);
    return hits[i].fn;
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
