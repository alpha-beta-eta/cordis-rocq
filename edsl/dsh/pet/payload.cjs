"use strict";
// dsh-pet 改写的闭包载荷:从 core 资源记下的登记里取出原插件的处理器。只拿到参数 (资源本身与名字),
// 拿不到 ctx;闭包在调用期才构造 (I.lazy),卸载后由运行时作废 (seal)。
//
//   route    core              原插件挂在 /dsh-pet-7340 前缀上的那个处理器
//   listener core event i      原插件第 i 个挂在 event 上的监听器
//   command  core name         原插件斜杠命令 name 的 handler
//   api      core group fn     原插件 provide 的 petApi7340[group][fn] (第三方登记余额/语音/识别/记忆实现的入口)
module.exports = (kind, core, ...args) => {
  switch (kind) {
    case "route":
      return core.rec.routes[0].handler;
    case "listener": {
      const [event, i] = args;
      const hits = core.rec.listeners.filter((l) => l.event === event);
      if (!hits[i]) throw new Error(`pet: no listener ${i} on ${event}`);
      return hits[i].fn;
    }
    case "command": {
      const def = core.rec.commands.get(args[0]);
      if (!def) throw new Error(`pet: no command ${args[0]}`);
      return def.handler;
    }
    case "api": {
      const [group, fn] = args;
      const f = core.rec.provides.get("petApi7340")?.[group]?.[fn];
      if (typeof f !== "function") throw new Error(`pet: no petApi7340.${group}.${fn}`);
      return f;
    }
    default:
      throw new Error(`pet payload: unknown kind ${kind}`);
  }
};
