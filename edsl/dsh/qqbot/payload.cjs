"use strict";
// dsh-qqbot 改写的闭包载荷:从资源取出原插件生成的东西。只拿到参数 (资源本身与冻结的值),拿不到 ctx;闭包在调用期才构造
// (I.lazy),卸载后由运行时作废。
//
//   tool      root name        交出原插件登记的工具定义 (整个对象,原样)
//   listener  root event       原插件在根 ctx 上挂的监听器
//   ask       root             user-questions/request 的应答者:原插件的 qqRoutedAsk 认得的 QQ 会话由它作答,别的交给 next
//                              (原插件把这一步做成替换 userQuestions.ask,改写不动真服务)
//   route     sub kind path    原插件登记的路由处理器
const { PASS } = require("./engine.cjs");

const factories = Object.freeze({
  tool: (root, name) => {
    const def = root.tools.find((d) => d.name === name);
    if (!def) throw new Error(`dsh-qqbot: no tool ${name}`);
    return () => def;
  },
  listener: (root, event) => {
    const hit = root.listeners.find((l) => l.event === event);
    if (!hit) throw new Error(`dsh-qqbot: no listener on ${event}`);
    return hit.fn;
  },
  ask: (root) => async (request, next) => {
    const r = await root.ask(request);
    return r === PASS ? next() : r;
  },
  route: (sub, kind, p) => {
    const hit = sub.routes.find((r) => r.kind === kind && r.path === p);
    if (!hit) throw new Error(`dsh-qqbot: no route ${kind} ${p}`);
    return hit.handler;
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
