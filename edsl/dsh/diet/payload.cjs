"use strict";
// dsh-token-diet 改写的闭包载荷:从资源 (engine.cjs 记下的业务闭包) 取出原插件的处理器。只拿到参数
// (资源本身与名字),拿不到 ctx;闭包在调用期才构造 (I.lazy),卸载后由运行时作废。
//
//   listener  root event   原插件挂在 event 上的监听器
//   rpc       carrier      原插件交给 connection.rpc.handle 的通道处理器
//   route     carrier      原插件退到 webServer 时登记的 prefix 路由的处理器
const factories = Object.freeze({
  listener: (root, event) => {
    const hit = root.listeners.find((l) => l.event === event);
    if (!hit) throw new Error(`token-diet: no listener on ${event}`);
    return hit.fn;
  },
  rpc: (carrier) => carrier.rpc[0].handler,
  route: (carrier) => carrier.routes[0].handler,
});
module.exports = (kind, ...args) => factories[kind](...args);
