"use strict";
// dsh-genui 改写的闭包载荷:从资源取出原插件生成的东西。只拿到参数 (资源本身与冻结的值),拿不到 ctx;闭包在调用期才
// 构造 (I.lazy),卸载后由运行时作废。
//
//   section  root tier                     那一档的段定义 { name, order, text } (文本由原插件的代码生成,见 engine.cjs)
//   route    root path                     原插件的静态路由处理器 (runtime.js 与 source map)
//   control  events data mode enabled show 档位端点。档位是外层的持久数据 data (edsl/EDSL.md 20.6):选过 (chosen) 即用它,
//                                          没选过即按条目配置里的 mode、enabled、show (原插件的 resolvePromptMode)。GET 报告当前档位;
//                                          POST 不碰提示段,只经 events 发 dsh-genui/prompt { mode, show },外层的反应 update-data,
//                                          写即重启外层,段由提示子 fiber 按新的档位 put;数据随条目配置写回,不要 settings。
// 请求体的读法、字段的校验与回答的形状同原插件的 createGenuiPromptControlHandler (dsh-genui 0.3.4, lib/index.js)。
const MODES = Object.freeze(["off", "mini", "standard", "plus"]);
const isMode = (m) => MODES.includes(m);
// 原插件的 resolvePromptMode:合法的 mode 优先,enabled 为 false 即 off,否则默认 standard
const resolve = (mode, enabled) => (isMode(mode) ? mode : enabled === false ? "off" : "standard");

function respond(res, status, body) {
  res.writeHead(status, { "content-type": "application/json; charset=utf-8", "cache-control": "no-store" });
  res.end(JSON.stringify(body));
}
async function readJsonObject(req) {
  const chunks = [];
  let total = 0;
  for await (const chunk of req) {
    const buffer = Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk);
    total += buffer.length;
    if (total > 256) throw new Error("body-too-large");
    chunks.push(buffer);
  }
  if (chunks.length === 0) return {};
  const parsed = JSON.parse(Buffer.concat(chunks).toString("utf8"));
  if (parsed === null || typeof parsed !== "object" || Array.isArray(parsed)) throw new Error("body-must-be-object");
  return parsed;
}

const factories = Object.freeze({
  section: (root, tier) => () => ({ name: root.name, order: root.order, text: root.texts[tier] }),
  route: (root, p) => {
    const hit = root.routes.get(p);
    if (!hit) throw new Error(`dsh-genui: no route ${p}`);
    return hit.handler;
  },
  control: (events, data, mode, enabled, show) => {
    const current = data.chosen ? data.mode : resolve(mode, enabled);
    const shown = data.chosen ? data.show : show !== false;
    return async (req, res) => {
      if (req.method === "GET") {
        respond(res, 200, { mode: current, showPromptToggle: shown, persisted: true });
        return;
      }
      if (req.method !== "POST") { respond(res, 405, { error: "method-not-allowed" }); return; }
      let payload;
      try { payload = await readJsonObject(req); } catch { respond(res, 400, { error: "invalid-json" }); return; }
      const next = isMode(payload.mode) ? payload.mode : undefined;
      const nextShow = typeof payload.showPromptToggle === "boolean" ? payload.showPromptToggle : undefined;
      if (next === undefined && nextShow === undefined) { respond(res, 400, { error: "mode-or-show-required" }); return; }
      const m = next ?? current, s = nextShow ?? shown;
      // 先回答再发出: 发出引起的写即重启外层, 这个处理器所在的子 fiber 随之卸载
      respond(res, 200, { mode: m, showPromptToggle: s });
      events.emit("dsh-genui/prompt", { mode: m, show: s });
    };
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
