"use strict";
// onebot-qq 改写的闭包载荷:从资源 (engine.cjs 记下的业务闭包) 取出原插件的处理器。只拿到参数 (资源本身与名字),
// 拿不到 ctx;闭包在调用期才构造 (I.lazy),卸载后由运行时作废。
//
//   listener  root event   原插件的聊天桥挂在 event 上的监听器 (session/event、session/flush)
const factories = Object.freeze({
  listener: (root, event) => {
    const hit = root.listeners.find((l) => l.event === event);
    if (!hit) throw new Error(`onebot-qq: no listener on ${event}`);
    return hit.fn;
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
