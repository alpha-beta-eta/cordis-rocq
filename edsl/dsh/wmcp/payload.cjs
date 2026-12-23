"use strict";
// windows-mcp 的载荷:从资源(engine.cjs 记下的业务闭包)取出处理器。I.lazy 参数里的资源句柄在构造时
// 已换成资源本身。监听器返回原处理器的返回值:agent/pre-step 是 waterfall,监听器要把 next() 的结果交回去。
// 原插件拿到的 agent 都换成替身(engine.cjs 文件头):exec.agent、调度守卫的 execution.agent、监听器载荷的 agent。
const { withFake } = require("./engine.cjs");
const factories = Object.freeze({
  route: (rec, p) => rec.routes.get(p),
  execute: (rec, name) => {
    const f = rec.tools.get(name).execute;
    return (args, exec, ...rest) => f(args, withFake(rec.root, exec), ...rest);
  },
  render: (rec, name) => rec.tools.get(name).output.render,
  guard: (rec) => {
    const g = rec.guards[0];
    return (execution, ...rest) => g(withFake(rec.root, execution), ...rest);
  },
  listener: (rootRec, ev) => {
    const [f] = rootRec.listeners.get(ev);
    // 经过这个监听器的 agent 记下来:插件卸载时撤掉它们的限制(见 engine.cjs 的 root.release)
    return (payload, ...rest) => {
      const p = withFake(rootRec, payload);
      if (p && typeof p === "object" && p.agent) rootRec.seen.add(p.agent);
      return f(p, ...rest);
    };
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
