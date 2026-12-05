"use strict";
// wallpaper-engine 主行改写的闭包载荷:从资源 (engine.cjs 记下的业务闭包) 取出原插件的处理器与服务值。只拿到
// 参数 (资源本身与名字),拿不到 ctx;闭包在调用期才构造 (I.lazy),卸载后由运行时作废。
//
//   route    root path    原插件交给 webServer.register 的路由的 handler
//   setting  part path    同上,经设置路由子 fiber 的资源 (它把读到的 loader 放进 root 的假 ctx),闭包随它作废
//   service  root name    hostServices 的 define:返回原插件交给 ctx.provide 的服务值
const routeOf = (rootRec, p) => {
  const hit = rootRec.routes.find((r) => r.path === p);
  if (!hit) throw new Error(`wallpaper-engine: no route ${p}`);
  return hit.handler;
};
const factories = Object.freeze({
  route: (root, p) => routeOf(root, p),
  setting: (part, p) => routeOf(part.rootRec, p),
  service: (root, name) => {
    const hit = root.services.find((s) => s.name === name);
    if (!hit) throw new Error(`wallpaper-engine: no service ${name}`);
    return () => hit.value;
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
