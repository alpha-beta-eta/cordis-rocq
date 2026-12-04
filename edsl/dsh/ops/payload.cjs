"use strict";
// dsh-ops 改写的闭包载荷:从资源 (engine.cjs 记下的业务闭包) 取出原插件的处理器与定义。只拿到参数
// (资源本身与名字),拿不到 ctx;闭包在调用期才构造 (I.lazy),卸载后由运行时作废。
//
//   listener    part event i     part 记下的第 i 个挂在 event 上的监听器
//   section     part i           part 记下的第 i 个提示段的定义 (thunk:端口在 put 时调用它)
//   service     part name        part 记下的 provide(name, 值) 的值 (thunk)
//   typert      part i           part 记下的第 i 份 typert 贡献 (thunk)
//   preset      part             part 记下的预设定义的 promise (thunk;原插件读完宿主的补丁片段才登记)
//   toolChange  root             外层的 tools/change 监听器:把同一个 args 数组依次交给各 part 记下的 dispatch
//                                函数 (原插件听的是元层的 internal/dispatch,形状 (type, name, args))
const factories = Object.freeze({
  listener: (part, event, i) => {
    const hits = part.listeners.filter((l) => l.event === event);
    if (!hits[i]) throw new Error(`dsh-ops: no listener ${i} on ${event}`);
    return hits[i].fn;
  },
  section: (part, i) => () => part.node.sections[i],
  service: (part, name) => () => part.node.provides.find((p) => p.name === name)?.value,
  typert: (part, i) => () => part.node.typert[i],
  preset: (part) => () => part.preset,
  toolChange: (root) => (...args) => {
    for (const fn of [...root.world.dispatchers]) fn("emit", "tools/change", args);
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
