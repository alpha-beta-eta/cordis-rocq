"use strict";
// dsh-pet 0.4.9 的资源:业务逻辑原样取自发布包随附的 TypeScript 源码 (src/host/),不复制、不改动。
//
// 与 whale 改写的区别:whale 在假 ctx 上跑整个 apply;这里按 src/host/index.ts 的 apply 逐步装配,但不调用它。
// apply 里的每一步在程序 (../../racket/dsh.rkt 的 edsl-pet) 里各有位置:
//
//   core    createHostSetup 与各 create* 工厂、四个内置语音实现、两个模块级设定、路由/会话监听/三个命令的
//           register* (在只记录的假 ctx 上运行:登记一律记下来,真正的登记由程序经端口逐项完成)。
//           release:原插件 registerLifecycle 的清理,再逆序运行记下的 ctx.effect 清理、注销语音实现、复位两个设定。
//   loops   registerLoops 与 registerTodoReminders (余额/碎碎念/待办轮询):它们的 ctx.effect 在获取时运行,
//           清理在释放时运行。
//   helper  startHelper (拉起 Electron 桌面 Helper);release 是 stopHelper。程序先经外部读取问世界"有没有图形显示",
//           没有就不获取它 (原插件在 startHelper 里自己查环境变量;判断移进程序之后,分支在分析里看得见)。
//
// 与原插件不同的地方都在生命周期上:
//   - 语音实现原插件用 ensure*Provider 写进模块级注册表,不留 disposer,同 id 已有就跳过 (闭包捕获第一次激活的
//     ctx,审计 R1 ✗)。这里直接 register*Provider,拿 disposer,随卸载注销,再激活时登记新的一份。
//   - setCityProvider、setDefaultLogger 是模块级设定 ("设为 v",没有逆)。这里获取时设定,释放时复位成模块的初始值
//     (覆盖式;进程里只有这一个写者,即本插件的这份源码)。
//   - Helper 的启动从 apply 末尾的裸调用变成撤销栈上的一项,卸载时先停 Helper 再拆其余部分。
//   - 可选的宿主服务 (deepseekAccount、speechToText、attachments) 经可选依赖读到,原插件在调用期软读。
//
// 源码的位置:PET_ROOT (包根);否则 $DSH_HOME/profiles/web/node_modules/dsh-pet (真实宿主上装了原插件、停用了它的条目);
// 否则 $PLUGINS_ROOT/dsh-pet/0.4.9/package。真实宿主上源码在 node_modules 下,Node 不对那里的 .ts 剥类型,
// 所以这里装一个只管这份源码的加载钩子 (module.registerHooks + stripTypeScriptTypes)。本文件要的宿主包
// (@deepseek-ai/dsh-credentials 的 credentialRef) 宿主只给原插件解析,所以经一个"位于"原插件源码目录的虚拟模块转出。
// paths.ts 按"宿主构建产物位于 lib/,其上一级即包根"算包根 (它自己的注释);源码在 src/host/ 下,照原样算出的是 src/,
// 素材 (assets/config.jsonc 等) 都找不到。所以它原样加载,只是位置换成 lib/ 下的一个虚拟路径,与发布的构建一致。

const path = require("path");
const fs = require("fs");
const nodeModule = require("module");
const { pathToFileURL, fileURLToPath } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的源码 (测试与宿主配置), 不写
const env = process.env;
function petRoot() {
  if (env.PET_ROOT) return env.PET_ROOT;
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  const installed = path.join(dshHome, "profiles", "web", "node_modules", "dsh-pet");
  if (fs.existsSync(path.join(installed, "src", "host", "index.ts"))) return fs.realpathSync(installed);
  return path.join(env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "dsh-pet", "0.4.9", "package");
}

// 虚拟模块:从原插件的位置转出本文件要的宿主包
const SHIM = "__edsl_host_imports.ts";
const SHIM_SOURCE = 'export { credentialRef } from "@deepseek-ai/dsh-credentials";';
// 只对这份源码剥类型;别的文件照常加载。钩子在进程里装一次,不撤:它只改这份源码在 node_modules 下的 .ts 怎样加载,
// 而载入的模块本来就留在进程的 ESM 缓存里,比任何 fiber 都长
let hooked = null; // payload-lint-allow module-state: 进程级的加载钩子只装一次 (见上)
function hookTypes(root) {
  if (hooked !== null) return;
  hooked = root;
  if (typeof nodeModule.registerHooks !== "function" || typeof nodeModule.stripTypeScriptTypes !== "function") return;
  const prefix = pathToFileURL(root + path.sep).href;
  const shim = pathToFileURL(path.join(root, "src", "host", SHIM)).href;
  const paths = pathToFileURL(path.join(root, "src", "host", "paths.ts")).href;
  const pathsAsBuilt = pathToFileURL(path.join(root, "lib", "__edsl_paths.ts")).href;
  nodeModule.registerHooks({
    resolve(specifier, context, next) {
      if (specifier === shim) return { url: shim, format: "module", shortCircuit: true };
      if (specifier.endsWith("paths.ts") && context.parentURL?.startsWith(prefix) && new URL(specifier, context.parentURL).href === paths)
        return { url: pathsAsBuilt, format: "module", shortCircuit: true };
      return next(specifier, context);
    },
    load(url, context, next) {
      if (url === shim) return { format: "module", source: SHIM_SOURCE, shortCircuit: true };
      if (url === pathsAsBuilt) {
        // paths.ts 没有类型语法;Node 不带 TypeScript 支持时 (ERR_NO_TYPESCRIPT) 原样加载即可
        const text = fs.readFileSync(fileURLToPath(paths), "utf8");
        let source = text;
        try { source = nodeModule.stripTypeScriptTypes(text); } catch (_) { /* 见上 */ }
        return { format: "module", source, shortCircuit: true };
      }
      if (url.startsWith(prefix) && url.endsWith(".ts") && url.includes("/node_modules/")) {
        const source = nodeModule.stripTypeScriptTypes(fs.readFileSync(fileURLToPath(url), "utf8"));
        return { format: "module", source, shortCircuit: true };
      }
      return next(url, context);
    },
  });
}

// 用到的源码模块 (src/host/ 下的相对路径 -> 模块)
const MODULES = Object.freeze([
  "plugin/setup.ts", "config.ts", "environment.ts", "log-file.ts", "plugin/http-route.ts", "plugin/command-chat.ts",
  "plugin/command-pet.ts", "plugin/loops.ts", "plugin/command-balance.ts", "plugin/session-watch.ts",
  "plugin/desktop-helper.ts", "plugin/balance-poll.ts", "plugin/chat-memory.ts", "plugin/session-notify.ts",
  "plugin/pet-lookup.ts", "plugin/download-report.ts", "plugin/work-status-bridge.ts", "plugin/todo-reminders.ts",
  "balance/providers/deepseek-official.ts", "voice/builtin-deepseek-asr.ts", "voice/builtin-deepseek-tts.ts",
  "voice/builtin-dsh.ts", "voice/builtin-edge.ts", "voice/registry.ts", "voice/speech-registry.ts", "voice/speak.ts",
  "voice/hear.ts", "todo/store.ts",
]);
// 源码模块的 import 只做一次:ESM 缓存本来就是进程级的,这里只缓存那个 promise。各次激活的状态都在 core 资源里
let loading = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿 (见上)
function load() {
  if (loading) return loading;
  const root = petRoot();
  hookTypes(root);
  loading = (async () => {
    const S = {};
    for (const m of MODULES) Object.assign(S, await import(pathToFileURL(path.join(root, "src", "host", m)).href)); // payload-lint-allow dynamic: 原插件的源码, lint 看不到; 它的效应由所在资源的释放兜底
    S.credentialRef = (await import(pathToFileURL(path.join(root, "src", "host", SHIM)).href)).credentialRef; // payload-lint-allow dynamic: 同上 (原插件 import 的宿主包, 经虚拟模块)
    return S;
  })();
  loading.catch(() => { loading = null; });
  return loading;
}

const noop = () => {};
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`pet ${what} differ from the program: got ${got.join(" ")}`);
}

// 宿主日志的替身:载荷拿不到 ctx.logger;原插件的文件日志 ($DSH_HOME/dsh-pet/logs.txt) 照常写
const baseLogger = Object.freeze({
  info: (m) => console.log(m), warn: (m) => console.warn(m), error: (m) => console.error(m), debug: noop,
});

// 只记录的假 ctx:ctx.effect 立即运行并记下清理;各项登记记下来,返回空的 disposer
function recordingCtx(services, rec) {
  const web = services.webServer;
  return {
    logger: baseLogger,
    effect(setup) { const d = setup(); if (typeof d === "function") rec.cleanups.push(d); return noop; },
    provide(name, value) { rec.provides.set(name, value); },
    get(name) { return services[name]; },
    on(event, fn) { rec.listeners.push({ event, fn }); return noop; },
    emit() { return []; },
    webServer: {
      get port() { return web?.port; },
      getOrigin: () => web.getOrigin(),
      register(route) { rec.routes.push(route); return noop; },
    },
    commands: { register(def) { rec.commands.set(def.name, def); return noop; } },
    credentials: services.credentials,
    llm: services.llm,
    agentDefaultModel: services.agentDefaultModel,
    connection: services.connection,
  };
}

// core:src/host/index.ts 的 apply,去掉轮询、Helper 与卸载清理的登记 (它们是另外两个资源与本资源的 release)
async function acquireCore(services, manifest) {
  const S = await load();
  const rec = { routes: [], commands: new Map(), listeners: [], provides: new Map(), cleanups: [] };
  const ctx = recordingCtx(services, rec);
  const disposers = [];
  try {
    const setup = S.createHostSetup(ctx);
    const { userRoot, log, configPaths, thumbUserRoot, memeDirsFor, standaloneAiPolicy, standaloneAiBalance, state,
      playback, workStatus, EXTERNAL_WORK_SESSION, nextExternalWorkSeq } = setup;
    const workStatusBridge = S.createWorkStatusBridge({ state, workStatus, EXTERNAL_WORK_SESSION });
    const { publishWorkStatus } = workStatusBridge;
    const downloadReport = S.createDownloadReport({ EXTERNAL_WORK_SESSION, nextExternalWorkSeq, publishWorkStatus, workStatus });
    const { reportDownload } = downloadReport;
    const petLookup = S.createPetLookup({ state, configPaths });
    const { lock, sleep, sleepRefusalText } = petLookup;
    const sessionNotify = S.createSessionNotify({ ctx, publishWorkStatus, state, workStatus });
    S.setCityProvider(() => {
      const city = S.readAllConfig(configPaths).main?.environmentCity;
      return typeof city === "string" && city.trim() !== "" ? city.trim() : undefined;
    });
    disposers.push(() => S.setCityProvider(() => undefined));
    disposers.push(() => S.setDefaultLogger(null)); // createHostSetup 里设的
    const chatMemory = S.createChatMemory({ ctx, configPaths, log, memeDirsFor, playback, state, userRoot });
    const { lastWhisperAt, publishWhisper, publishSleepTalk, chatWithPet, getActivePetId, setActivePetId } = chatMemory;
    const balancePoll = S.createBalancePoll({ ctx, configPaths, getActivePetId, log, state, standaloneAiBalance });
    const { effectivePetList, balancePeriodSec, whisperPeriodSec, refreshBalance, resolveActivePetId, petDisplayName } = balancePoll;
    const todos = new S.TodoStore({ file: path.join(userRoot, S.TODO_FILE_NAME), log });
    let httpRoute = null;
    const desktopHelper = S.createDesktopHelper({
      ctx, configPaths, effectivePetList, log, reportDownload, thumbUserRoot,
      getHandlePetRoute: () => httpRoute.handlePetRoute,
    });
    // 内置语音实现:直接登记,留下 disposer (原插件的 ensure*Provider 不留)
    disposers.push(S.registerVoiceProvider(S.EDGE_PROVIDER));
    disposers.push(S.registerSpeechProvider(S.createDshSpeechProvider({ speechToText: () => setup.optionalService("speechToText") })));
    const resolveDeepseekKey = async () => {
      const dedicated = setup.standaloneDeepseekKey();
      if (dedicated) return dedicated;
      const standalone = setup.standaloneAiBalance();
      if (standalone?.provider === S.DEEPSEEK_OFFICIAL_PROVIDER_ID && standalone.apiKey) return standalone.apiKey;
      const resolved = await services.credentials.resolve(S.credentialRef("DEEPSEEK_API_KEY"));
      return resolved?.value;
    };
    disposers.push(S.registerVoiceProvider(S.createDeepseekTtsProvider({ resolveKey: resolveDeepseekKey })));
    disposers.push(S.registerSpeechProvider(S.createDeepseekAsrProvider({ resolveKey: resolveDeepseekKey })));
    const deps = {
      ...setup, ...petLookup, ...workStatusBridge, ...chatMemory, ...balancePoll, ...desktopHelper, ...sessionNotify,
      ctx, todos,
      environment: (opts) => S.currentEnvironment({
        force: opts?.fresh === true,
        ...(opts?.city === undefined ? {} : { city: opts.city }),
      }),
      voice: S.createVoiceService({
        userRoot, log,
        configuredVoice: () => {
          const name = S.readAllConfig(configPaths).main?.voiceName;
          return typeof name === "string" && name ? name : undefined;
        },
      }),
      speech: S.createHearService({
        configuredProvider: () => {
          const provider = S.readAllConfig(configPaths).main?.speechProvider;
          return typeof provider === "string" && provider ? provider : undefined;
        },
      }),
    };
    httpRoute = S.createHttpRoute(deps);
    S.registerHttpRoute(ctx, httpRoute.handlePetRoute);
    S.registerSessionWatch({ ctx, ...sessionNotify, publishWorkStatus, workStatus });
    S.registerBalanceCommand({ ctx, effectivePetList, refreshBalance, sleep, sleepRefusalText });
    S.registerPetCommand({ ctx, effectivePetList, petDisplayName, resolveActivePetId, setActivePetId });
    S.registerChatCommand({ ctx, chatWithPet, log, publishWhisper, resolveActivePetId, sleep, sleepRefusalText });

    same("routes", rec.routes.map((r) => `${r.kind} ${r.path}`), manifest.routes);
    same("commands", [...rec.commands.keys()], manifest.commands);
    same("events", rec.listeners.map((l) => l.event), manifest.events);
    same("provides", [...rec.provides.keys()], manifest.provides);

    // 轮询与 Helper 要的东西 (另外两个资源用);卸载清理是 registerLifecycle 的那一段
    const loopDeps = {
      balancePeriodSec, configPaths, lastWhisperAt, lock, log, publishWhisper, publishSleepTalk, refreshBalance, sleep,
      standaloneAiPolicy, whisperPeriodSec, effectivePetList, state, todos,
    };
    const teardown = () => {
      desktopHelper.markDisposed();
      workStatusBridge.stopWorkStatusFlush();
      downloadReport.stopDownloadSlotTimer();
      lock.releaseAll();
      playback.cancelAll();
      state.cancelAll();
      desktopHelper.stopHelper("dsh-host-stop");
    };
    return { S, ctx, rec, deps, loopDeps, desktopHelper, teardown, disposers, released: false };
  } catch (e) {
    for (const d of [...rec.cleanups].reverse()) { try { d(); } catch (_) { /* 获取失败时尽力收尾 */ } }
    for (const d of [...disposers].reverse()) { try { d(); } catch (_) { /* 同上 */ } }
    throw e;
  }
}
function releaseCore(core) {
  if (core.released) return;
  core.released = true;
  const errs = [];
  const run = (f) => { try { f(); } catch (e) { errs.push(String(e?.message ?? e)); } };
  run(core.teardown);
  for (const d of [...core.rec.cleanups].reverse()) run(d);
  for (const d of [...core.disposers].reverse()) run(d);
  if (errs.length) throw new Error(`pet core: ${errs.length} cleanup(s) failed: ${errs.join("; ")}`);
}

// loops:registerLoops 与 registerTodoReminders,在只收清理的 ctx 上运行
function acquireLoops(core) {
  const cleanups = [];
  const ctx = Object.create(core.ctx);
  ctx.effect = (setup) => { const d = setup(); if (typeof d === "function") cleanups.push(d); return noop; };
  const d = core.loopDeps;
  const { S } = core;
  try {
    S.registerLoops({
      ctx, balancePeriodSec: d.balancePeriodSec, configPaths: d.configPaths, lastWhisperAt: d.lastWhisperAt, lock: d.lock,
      log: d.log, publishWhisper: d.publishWhisper, publishSleepTalk: d.publishSleepTalk, refreshBalance: d.refreshBalance,
      sleep: d.sleep, standaloneAiPolicy: d.standaloneAiPolicy, whisperPeriodSec: d.whisperPeriodSec,
    });
    S.registerTodoReminders({
      ctx, effectivePetList: d.effectivePetList,
      isVoiceTodoEnabled: () => S.readAllConfig(d.configPaths).main?.voiceTodoEnabled === true,
      lock: d.lock, log: d.log, sleep: d.sleep, state: d.state, todos: d.todos, waiterCount: () => d.state.waiterCount(),
    });
  } catch (e) {
    for (const c of [...cleanups].reverse()) { try { c(); } catch (_) { /* 获取失败时尽力收尾 */ } }
    throw e;
  }
  return { cleanups };
}
function releaseLoops(h) {
  for (const c of [...h.cleanups].reverse()) c();
  h.cleanups.length = 0;
}

const core = Object.freeze({ acquire: acquireCore, release: releaseCore });
const loops = Object.freeze({ acquire: acquireLoops, release: releaseLoops });
const helper = Object.freeze({
  acquire(c) { c.desktopHelper.startHelper(); return c; },
  release(c) { c.desktopHelper.stopHelper("dsh-host-stop"); },
});

module.exports = { core, loops, helper, petRoot, load };
