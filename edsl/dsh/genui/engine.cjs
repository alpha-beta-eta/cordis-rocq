"use strict";
// dsh-genui 的资源:业务逻辑原样取自发布包 dsh-genui@0.3.4 (lib/index.js),不复制、不改动。
// 生命周期写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),见 docs/EDSL.md 10.45。
//
// 原插件的 apply(ctx, config) 在一个 fiber 里 (inject systemPrompt、webServer):建档位控制 (提示段按 off/mini/standard/plus
// 四档,off 撤段,其余换段的文本),一个 effect 把档位设成 standard、卸载时设成 off;ctx.inject(['settings']) 的回调把控制
// 换成"持久化"的那个 (启动时按 settings 的值设档位,改档位时写回);三条路由:档位端点 /api/dsh-genui/prompt (POST 当场换段),
// 运行时 /dsh-genui/runtime.js 与它的 source map。档位因此是插件自己的状态,逆与状态有关 (审计 C3)。
//
//   root   在只记录的假 ctx 上跑一次 apply:systemPrompt.section 只记下段的定义,路由只记下处理器,effect 当场运行、清理
//          记下来。再用原插件自己的档位端点 (假的 POST) 切到 mini、plus,于是三档的文本都由原插件的代码生成,记下来。
//          settings 的 inject 回调只记下、不运行:档位不再是插件的状态,而是条目配置的 volatile 字段 (外部世界)。
//   part   档位端点所在子 fiber 读到的 settings (可选),release 时清掉。
//
// 记下的路由路径、inject 的依赖、段名与次序必须与程序声明的相同,否则获取失败,以免原插件换了版本而程序还按旧清单登记。

const path = require("path");
const fs = require("fs");
const { pathToFileURL } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的发布包 (测试与宿主配置), 不写
const env = process.env;
function original() {
  if (env.GENUI_ORIG) return env.GENUI_ORIG;
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  const installed = path.join(dshHome, "profiles", "web", "node_modules", "dsh-genui", "lib", "index.js");
  if (fs.existsSync(installed)) return fs.realpathSync(installed);
  return path.join(env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "dsh-genui", "0.3.4", "package", "lib", "index.js");
}

const noop = () => {};
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`dsh-genui ${what} differ from the program: got ${got.join(" ")}`);
}
function runCleanups(cleanups) {
  for (const d of cleanups.splice(0).reverse()) { try { d(); } catch (_) {} }
}

let loading = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿
function load() {
  loading ??= import(pathToFileURL(original()).href); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
  loading.catch(() => { loading = null; });
  return loading;
}

// 原插件的档位端点收到的假 POST
async function post(handler, body) {
  const chunks = [Buffer.from(JSON.stringify(body))];
  const req = { method: "POST", async *[Symbol.asyncIterator]() { yield* chunks; } };
  let status = 0;
  const res = { writeHead(s) { status = s; }, end() {} };
  await handler(req, res);
  if (status !== 200) throw new Error(`dsh-genui: the prompt endpoint answered ${status} to ${JSON.stringify(body)}`);
}

const PROMPT = "/api/dsh-genui/prompt";
const TIERS = Object.freeze(["mini", "standard", "plus"]);

const root = Object.freeze({
  // config:条目配置里的段名与次序;want:程序声明的路由路径与 inject 的依赖
  async acquire(config, want) {
    const mod = await load();
    if (typeof config.sectionName !== "string" || typeof config.sectionOrder !== "number")
      throw new Error("dsh-genui: the entry config has no sectionName/sectionOrder (the original's Config gives defaults)");
    const rec = { sections: [], routes: new Map(), injects: [], cleanups: [], name: config.sectionName, order: config.sectionOrder, texts: {} };
    const logger = Object.freeze({
      debug: noop,
      info: (...a) => console.info("[dsh-genui]", ...a),
      warn: (...a) => console.warn("[dsh-genui]", ...a),
      error: (...a) => console.error("[dsh-genui]", ...a),
    });
    const systemPrompt = Object.freeze({ section(def) { rec.sections.push(def); return noop; } });
    const webServer = Object.freeze({ register(route) { rec.routes.set(route.path, route); return noop; } });
    const ctx = {
      systemPrompt,
      webServer,
      logger,
      effect(f) {
        const d = f();
        if (typeof d === "function") rec.cleanups.push(d);
        return noop;
      },
      inject(names) { rec.injects.push(names.join(" ")); return noop; },
    };
    try {
      mod.apply(ctx, { sectionName: config.sectionName, sectionOrder: config.sectionOrder, promptEnabled: true, showPromptToggle: true });
      same("routes", [...rec.routes.keys()], want.routes);
      same("injects", rec.injects, want.injects);
      // effect 设成了 standard;再经原插件自己的端点切到 mini、plus
      const prompt = rec.routes.get(PROMPT)?.handler;
      if (typeof prompt !== "function") throw new Error("dsh-genui: no prompt endpoint");
      await post(prompt, { mode: "mini" });
      await post(prompt, { mode: "plus" });
      same("sections", rec.sections.map((d) => d.name), [rec.name, rec.name, rec.name]);
      if (rec.sections.some((d) => d.order !== rec.order)) throw new Error("dsh-genui: a section has another order");
      const [standard, mini, plus] = rec.sections;
      Object.assign(rec.texts, { standard: standard.text, mini: mini.text, plus: plus.text });
      if (TIERS.some((t) => typeof rec.texts[t] !== "string" || !rec.texts[t])) throw new Error("dsh-genui: a tier has no text");
    } catch (e) {
      runCleanups(rec.cleanups);
      throw e;
    }
    return rec;
  },
  release(rec) {
    runCleanups(rec.cleanups);
  },
});

const part = Object.freeze({
  // services:档位端点所在子 fiber 读到的服务 (settings 缺席时为 null)
  acquire(rootRec, services) {
    const names = Object.keys(services);
    if (names.some((n) => n !== "settings")) throw new Error(`dsh-genui: unexpected services ${names.join(" ")}`);
    return { rootRec, settings: services.settings ?? null };
  },
  release(rec) {
    rec.settings = null;
  },
});

module.exports = { root, part, load, TIERS, PROMPT };
