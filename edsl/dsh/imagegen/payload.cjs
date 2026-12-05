"use strict";
// dsh-image-gen 改写的闭包载荷:从资源取出原插件生成的东西。只拿到参数 (资源本身与冻结的值),拿不到 ctx;闭包在调用期才
// 构造 (I.lazy),卸载后由运行时作废。
//
//   tool      root name              交出原插件 defineTool 交出的工具定义 (整个对象,原样)
//   route     sub kind path          原插件登记的路由处理器 (已经包了原插件自己的准入检查)。订阅登录那条另包一层:回答里
//                                    有授权地址时,记下其中的 redirect_uri,root 释放时关掉那个回调服务器 (engine.cjs)
//   context   sub name               原插件交给 systemPrompt.context 的定义 { name, order, text }
//   listener  sub event              原插件在 credentials 上挂的监听器
const LOGIN = "/plugins/dsh-image-gen/subscription-login";

function noteLogin(rootRec, chunk) {
  try {
    const body = JSON.parse(Buffer.isBuffer(chunk) ? chunk.toString("utf8") : String(chunk));
    if (body?.ok === true && typeof body.url === "string") {
      const r = new URL(body.url).searchParams.get("redirect_uri");
      if (r) rootRec.logins.add(r);
    }
  } catch (_) {}
}

const factories = Object.freeze({
  tool: (root, name) => {
    const def = root.tools.find((d) => d.name === name);
    if (!def) throw new Error(`dsh-image-gen: no tool ${name}`);
    return () => def;
  },
  route: (sub, kind, p) => {
    const hit = sub.routes.find((r) => r.kind === kind && r.path === p);
    if (!hit) throw new Error(`dsh-image-gen: no route ${kind} ${p}`);
    if (p !== LOGIN) return hit.handler;
    const rootRec = sub.rootRec;
    return (req, res) => {
      const end = res.end;
      res.end = function (chunk, ...rest) {
        if (chunk != null) noteLogin(rootRec, chunk);
        return end.call(this, chunk, ...rest);
      };
      return hit.handler(req, res);
    };
  },
  context: (sub, name) => {
    const def = sub.contexts.find((c) => c.name === name);
    if (!def) throw new Error(`dsh-image-gen: no prompt context ${name}`);
    return () => def;
  },
  listener: (sub, event) => {
    const hit = sub.listeners.find((l) => l.event === event);
    if (!hit) throw new Error(`dsh-image-gen: no listener on ${event}`);
    return hit.fn;
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
