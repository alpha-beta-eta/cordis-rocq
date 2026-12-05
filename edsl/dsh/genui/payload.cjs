"use strict";
// dsh-genui 改写的闭包载荷:从资源取出原插件生成的东西。只拿到参数 (资源本身与冻结的值),拿不到 ctx;闭包在调用期才
// 构造 (I.lazy),卸载后由运行时作废。
//
//   section  root tier                     那一档的段定义 { name, order, text } (文本由原插件的代码生成,见 engine.cjs)
//   route    root path                     原插件的静态路由处理器 (runtime.js 与 source map)
//   control  part mode enabled show        档位端点。GET 报告条目配置里的档位;POST 只经 settings 写条目配置的 volatile 字段,
//                                          不碰提示段:loader 提交之后发 loader/volatile-update,适配层只重载读了档位的子 fiber
//                                          (docs/EDSL.md 10.45),段由那个子 fiber 按新的档位 put。没有 settings 时 POST 答 503:
//                                          档位只在条目配置里,没有地方写 (原插件这时只改内存里的档位,重载即丢)。
// 请求体的读法、字段的校验与回答的形状同原插件的 createGenuiPromptControlHandler (dsh-genui 0.3.4, lib/index.js)。
const MODES = Object.freeze(["off", "mini", "standard", "plus"]);
const isMode = (m) => MODES.includes(m);
// 原插件的 resolvePromptMode:合法的 mode 优先,enabled 为 false 即 off,否则默认 standard
const resolve = (mode, enabled) => (isMode(mode) ? mode : enabled === false ? "off" : "standard");

// 原插件的 findPromptSettingsEntry,优先认改写自己的条目
const ENTRY_PREFERENCE = Object.freeze(["edsl-genui", "genui", "dsh-genui"]);
function mentionsPrompt(d) {
  const v = d.value;
  if (v !== null && typeof v === "object" && ("promptEnabled" in v || "promptMode" in v || "showPromptToggle" in v)) return true;
  const schema = JSON.stringify(d.schema ?? null);
  return schema.includes("\"promptEnabled\"") || schema.includes("\"promptMode\"") || schema.includes("\"showPromptToggle\"");
}
function entryOf(settings) {
  const rows = (typeof settings.describe === "function" ? settings.describe() : []).filter(mentionsPrompt);
  for (const id of ENTRY_PREFERENCE) if (rows.some((d) => d.ns === id)) return id;
  return rows.length === 1 ? rows[0].ns : "edsl-genui";
}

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
  control: (part, mode, enabled, show) => {
    const current = resolve(mode, enabled);
    const shown = show !== false;
    return async (req, res) => {
      if (req.method === "GET") {
        respond(res, 200, { mode: current, showPromptToggle: shown, persisted: part.settings !== null });
        return;
      }
      if (req.method !== "POST") { respond(res, 405, { error: "method-not-allowed" }); return; }
      let payload;
      try { payload = await readJsonObject(req); } catch { respond(res, 400, { error: "invalid-json" }); return; }
      const next = isMode(payload.mode) ? payload.mode : undefined;
      const nextShow = typeof payload.showPromptToggle === "boolean" ? payload.showPromptToggle : undefined;
      if (next === undefined && nextShow === undefined) { respond(res, 400, { error: "mode-or-show-required" }); return; }
      const settings = part.settings;
      if (settings === null) { respond(res, 503, { error: "settings-unavailable" }); return; }
      const m = next ?? current, s = nextShow ?? shown;
      try {
        await settings.update(entryOf(settings), { promptMode: m, promptEnabled: m !== "off", showPromptToggle: s });
      } catch (e) {
        console.warn("[dsh-genui] failed to persist prompt state", e);
        respond(res, 500, { error: "persist-failed" });
        return;
      }
      respond(res, 200, { mode: m, showPromptToggle: s });
    };
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
