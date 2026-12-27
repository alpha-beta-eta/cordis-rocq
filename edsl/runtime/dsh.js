"use strict";
// dsh.js — dsh 宿主服务的端口(见 cordis.js 的 definePort)。require 一次即声明。
//
// 端口的元数据(服务名、能否 read、put 值的形状)在 ../hosts/dsh.json,前端(Racket、OCaml)按同一张表在
// 展开期/类型上检查;这里只给出每个端口的 put 落到哪个登记 API,并核对两边列出的端口相同。
// 插件声明 host: "dsh" 时,这些键才是端口;没有声明 host 的插件,同名的键仍是普通的 EDSL 键。
//
// 宿主的登记是 owned 还是 bare(checker/lib/host.mjs 文件头;出处是 deepseek-harness 源码):
//
//   tools      put({ name, description, parameters, output, execute, presentCall?, when? })
//                → tools.register(def, { when }),owned(经调用者的 ctx.effect),同层重名抛错
//              put({ guard })                  → tools.guard(guard):调度时的同步否决,owned
//              put({ name, define })           → tools.register(define()),owned:define 交出完整的工具定义 (原插件
//                                                defineTool 交出的那个),它的 name 必须是 name。程序里写出的是名字
//              read 得到 tools 服务本身(载荷查询工具表用;登记一律经 put)
//   webServer  put({ kind?, path, handler })  → webServer.register(route),kind 默认 exact;bare;重名抛错
//              put({ upgrade, handler })       → webServer.registerUpgrade({ path: upgrade, handler });bare;重名抛错
//              put({ tapIndex })               → webServer.tapIndex(tapIndex);bare
//              read 得到 webServer 服务本身(载荷查询用,如 protocol)
//   skills     put({ provider }) → skills.registerProvider(provider),全局层上的技能 provider,owned;read 得到服务本身
//   commands   put({ name, description, handler, input? }) → commands.register(def),owned(返回 effect 的 disposer),
//              同层重名抛错
//              put({ name, define }) → commands.register(define()),owned:define 交出完整的命令定义 (原插件登记的那个,
//              可以带 definitionId 等别的字段),它的 name 必须是 name
//   connection put({ path, methods, fetch, requestBody? }) → connection.fetch.register(route):精确路径的 Fetch 路由
//              (dsh 前端经连接发来的 POST 等),owned(经调用者的 ctx.effect),重名抛错。read 得到 connection 服务本身
//              put({ channel, handler }) → connection.rpc.handle(channel, handler):一个 RPC 通道 (宿主在效应里用调用者的
//              webServer 登记 prefix 路由,替它做浏览器的认证),owned。宿主要求调用者 inject 了 webServer。
//              dsh 0.2.2 的 rpc.handle 经 connection 服务自己的 ctx 解析 webServer (Cordis 的 shadow),第三方调用者一律
//              抛 "cannot get property "webServer" without inject" (checker/FINDINGS.md, token-diet 一节);这时改用同一个
//              服务的 register(调用者的 ctx, channel, handler):rpc.handle 本来就转给它,只是 owner 换成真正的调用者。
//              0.3 的 rpc.handle 已用调用者的 ctx (PROTOTYPE.md 10.55),调用者 inject 了 webServer 就直接成功,不走这个分支
//   sessionProjections
//              put({ key, stateVersion, define, onHandle? }) → sessionProjections.register(define()),owned。
//              define 是载荷 thunk,交出完整的投影定义 (init/apply/wire 都是载荷的闭包),它的 key、stateVersion 必须与
//              put 里写的相同:程序里写出的就是登记的。同一个 key 宿主按引用计数共享 (stateVersion 不同则抛错),不是冲突。
//              register 异步交出句柄 (handle.stateOf 读投影状态),onHandle 收下它。read 得到服务本身
//   systemPrompt
//              put({ name, define }) → systemPrompt.section(define()),owned;define 交出的段名必须是 name,
//              或 name 加实例序号 ":n" (同一族段的第 n 个实例:宿主要求段名唯一,dsh-ops 的段按登记次序这样编号)。
//              put({ context, define }) → systemPrompt.context(define()),owned:动态上下文 (每次组装提示时调用 text),
//              交出的名字必须是 context。read 得到服务本身 (载荷用 getSectionOrder 算段的次序)
//   agentPresets
//              put({ id, define }) → agentPresets.register(定义),owned (宿主交回 disposer 的 promise,撤销时调用)。
//              define 交出定义或它的 promise,定义的 id 必须是 id。read 得到服务本身
//   typert     put({ package, face, define }) → typert.register(define()),owned (经服务自己 ctx 的 effect);
//              交出的 package、face 必须与 put 里写的相同。同一个 package+face 重名抛错。
//              read 得到服务本身 (改写交给原插件的假 ctx, 原插件的 register 在那里被记下)
//   settings   put({ auto }) → settings.configure({ auto }, 条目的根 fiber):本条目的设置页策略 (auto 为假时宿主不按
//              volatile 字段自动生成表单),owned (撤销即还原)。宿主按条目根 fiber 记策略,所以交条目的根 fiber,
//              不交 put 所在的子 fiber;同一个条目只能登记一次 (宿主抛错)。read 得到服务本身
//   hostServices
//              环境端口。put({ name, define }) → ctx.provide(name, define()):给宿主的 (非 EDSL 的) 依赖者提供一个
//              Cordis 服务,值是载荷交出的对象;随撤销收回。与 EDSL 的 provide 不同,值不包成绑定,名字也不进键的检查
//   events     环境端口(不是服务,总在场)。put({ event, handler, prepend?, global? }) → ctx.on(event, handler, { prepend, global }),
//              owned。global:按作用域 (如 agent) 派发的事件,根作用域上的监听器也收到 (dsh 的 approval/request、
//              user-questions/request、agent/assistant-stream 都按 agent 作用域派发)。
//              prepend 为真时排在已有监听器之前 (waterfall 事件上决定谁先看到结果)。
//              监听器是对事件总线的贡献(OPLIB 第 5 节):随卸载撤销,卸载后宿主缓存的 handler 调用即抛错。
//              与 I.on 不同:I.on 的反应是子 fiber,效应入栈;这里的 handler 是载荷,只在调用期运行。
//              read 得到发射器 { emit(name, ...args) } (见下面的 reads):载荷在调用期发宿主事件,读它的 fiber 卸载后即作废。
//   pluginConfig 环境端口,只读:得到根插件条目的配置 (Cordis 交给 apply 的 config) 的拷贝。改了配置 Cordis 重启根插件。
//   liveConfig 环境端口,只读:得到 { current() },载荷在调用期取根插件条目当时的配置 (volatile 字段取出值的拷贝)。
//              loader 就地提交 volatile 字段时不重挂,current() 读到新值;读它的 fiber 卸载后调用即抛错。
//              这是载荷在调用期读外部状态,不进程序的分支 (要按配置分支,用外部读取 pluginConfig,edsl/PROTOTYPE.md 10.45、10.46)
//   dnsOrder   层目标(docs/extensions/LAYERS.md,layers.js):进程的 dns 默认解析序,值层,值域 ipv4first ipv6first verbatim。
//              put({ set, prio? }) 加一层;所有者写 dns.setDefaultResultOrder,最后一层撤掉时写回装上时的值。
//              所有者独占是假设:进程里别的代码不直接调 setDefaultResultOrder,调了就记为漂移,不覆盖。
//   credentials / deepseekAccount / sessionTitle / sessions / sessionController / agents / agentDefaultModel / llm /
//   speechToText / attachments / sessionQuery / sessionProjectionCache / sessionPersistence / storageDomain /
//   appReady / settings / skills / workspaceRegistry / dshHomePath / subprocess / sandboxPolicy / sandbox /
//   ptcRuntime / shellEnv / fs / workingDirectory / approval / jobs / remote / pluginPackages / tuiPanels /
//   subagents / profileContext / loader (只读: 改写的 wallpaper-engine 在调用期列条目, 不经它编排) / userQuestions /
//   compaction / webStartup (dsh-prime-memory 读它的 trustedHosts)
//              只读端口:read 得到宿主服务本身,作为能力交给载荷(载荷在调用期用它)。服务换了实例,
//              Cordis 按 inject 重载依赖者,与读一个 EDSL 提供者的 F 相同;可选的(deepseekAccount、
//              sessionTitle 在老宿主上没有)写进 optional,出现或消失时重载。
//
// 世界(外部读取 ext,errors/Async.v,edsl/PROTOTYPE.md 10.20):dsh 宿主给的外部世界只回答两种请求,都是进程环境的事实,
// 一次运行里不变(运行时另按组件与请求记住回答):
//   { kind: "display" }          这台机器有没有图形显示:非 Linux 恒为 true,Linux 看 DISPLAY 或 WAYLAND_DISPLAY
//   { kind: "env", name }        环境变量 name 的值,没有时是 null
// 别的请求一律拒绝(外部拒绝,加载失败)。require 本模块即装上这个世界。
//
// 作用域 agent(交集生命期,EXTENSIONS.md 第 3 节;edsl/PROTOTYPE.md 10.9):
//   作用域实例是 agent/created 载荷里的 agent 对象,它的上下文是 agent.ctx。agent/disposed(载荷的 agent
//   是同一个对象)即结束。
//   restrict   put({ deny, allow? } 或 { allow }) → agent.ctx 上的 tools.restrict(filter),限制 agent 能看到的
//              全局工具;返回的 disposer 收进反应子 fiber 的撤销栈。空的过滤器、未登记的工具名都会抛错。
//   条目 (I.entry, edsl/PROTOTYPE.md 10.49):{ preset },agent 当前由哪个预设组合 (字符串,没有时是 null)。取法同 dsh 的预设
//              解析:agentPresets.composedPreset(agent.ctx),其次会话投影 sessionProjections.stateOf(会话, "agentPreset"),
//              其次会话头的 agentPreset。这两个服务是宿主的基础设施 (同 list 用的 agents),不算程序的依赖;不在即跳过。
//              会话的 session/event (如 agent-preset/selected) 报告条目可能变了,适配层重新取,变了即重挂子 fiber。

const { definePort, defineScope, useWorld, useDataWriter } = require("./cordis.js");
const { defineTargets } = require("./layers.js");
const dns = require("dns");
const table = require("../hosts/dsh.json");

// 写 dns 解析序的原函数。端口表给 dnsOrder 写 external: "base" 时(docs/extensions/LAYERS.md 3.1;现在没有开,理由见 L8 的结果),所有者装上期间把
// dns.setDefaultResultOrder 换成拦截函数:合法的值只换 base,不合法的照旧交给原函数(它会抛错);所有者的 set 绕过拦截。
const setOrder = dns.setDefaultResultOrder;
const ORDERS = ["ipv4first", "ipv6first", "verbatim"];
defineTargets("dsh", table, {
  dnsOrder: {
    get: () => dns.getDefaultResultOrder(),
    set: (v) => setOrder.call(dns, v),
    intercept(onWrite) {
      const prev = dns.setDefaultResultOrder;
      const ours = function setDefaultResultOrder(v) { if (ORDERS.includes(v)) onWrite(v); else setOrder.call(dns, v); };
      dns.setDefaultResultOrder = ours;
      return () => { if (dns.setDefaultResultOrder === ours) dns.setDefaultResultOrder = prev; };
    },
  },
});

const puts = {
  tools(tools, value) {
    if (value.guard !== undefined) return tools.guard(value.guard);
    if (value.define !== undefined) {
      const def = value.define();
      if (def?.name !== value.name) throw new Error(`tools: the tool is ${def?.name}, the program says ${value.name}`);
      return tools.register(def);
    }
    const { when, ...def } = value;
    return tools.register(def, when === undefined ? {} : { when });
  },
  webServer(ws, value) {
    if (value.upgrade !== undefined) return ws.registerUpgrade({ path: value.upgrade, handler: value.handler });
    if (value.tapIndex !== undefined) return ws.tapIndex(value.tapIndex);
    return ws.register({ kind: value.kind ?? "exact", path: value.path, handler: value.handler });
  },
  skills(skills, value) {
    return skills.registerProvider(value.provider);
  },
  commands(commands, value) {
    if (value.define !== undefined) {
      const def = value.define();
      if (def?.name !== value.name) throw new Error(`commands: the command is ${def?.name}, the program says ${value.name}`);
      return commands.register(def);
    }
    return commands.register(value);
  },
  settings(settings, value, _ctx, entry) {
    return settings.configure({ auto: value.auto }, entry);
  },
  events(_, value, ctx) {
    if (!value.prepend && !value.global) return ctx.on(value.event, value.handler);
    return ctx.on(value.event, value.handler, { ...(value.prepend ? { prepend: true } : {}), ...(value.global ? { global: true } : {}) });
  },
  connection(connection, value, ctx) {
    if (value.channel !== undefined) {
      try {
        return connection.rpc.handle(value.channel, value.handler);
      } catch (e) {
        if (!/cannot get property "webServer" without inject/.test(e?.message) || typeof connection.register !== "function") throw e;
        return connection.register(ctx, value.channel, value.handler);
      }
    }
    const { path, methods, fetch, requestBody } = value;
    return connection.fetch.register({ path, methods, requestBody: requestBody ?? "buffered", fetch });
  },
  sessionProjections(projections, value) {
    const def = value.define();
    if (def?.key !== value.key || def?.stateVersion !== value.stateVersion)
      throw new Error(`sessionProjections: the definition is ${def?.key}@${def?.stateVersion}, the program says ${value.key}@${value.stateVersion}`);
    const pending = projections.register(def);
    if (value.onHandle) pending.then(value.onHandle, () => {});
    return () => pending.then((h) => h.dispose(), () => {});
  },
  agentPresets(presets, value) {
    // register 是异步的 (交出 disposer 的 promise); define 可以交出定义的 promise (原插件读宿主的补丁片段之后才有定义)
    let dead = false, release;
    const pending = Promise.resolve(value.define()).then(async (def) => {
      if (def?.id !== value.id) throw new Error(`agentPresets: the preset is ${def?.id}, the program says ${value.id}`);
      if (dead) return;
      const r = await presets.register(def);
      if (dead) await r(); else release = r;
    });
    pending.catch(() => {});
    return () => { dead = true; return release?.(); };
  },
  typert(typert, value) {
    const def = value.define();
    if (def?.package !== value.package || def?.face !== value.face)
      throw new Error(`typert: the contribution is ${def?.package}/${def?.face}, the program says ${value.package}/${value.face}`);
    return typert.register(def);
  },
  hostServices(_, value, ctx) {
    return ctx.provide(value.name, value.define());
  },
  systemPrompt(prompt, value) {
    const def = value.define();
    if ("context" in value) {
      if (def?.name !== value.context) throw new Error(`systemPrompt: the context is ${def?.name}, the program says ${value.context}`);
      return prompt.context(def);
    }
    // 段名是 name,或 name 加实例序号 ":n" (同一族的第 n 个实例,宿主要求段名唯一;dsh-ops 这样编号)
    const named = typeof def?.name === "string" && (def.name === value.name || /^:\d+$/.test(def.name.slice(value.name.length)) && def.name.startsWith(value.name));
    if (!named) throw new Error(`systemPrompt: the section is ${def?.name}, the program says ${value.name}`);
    return prompt.section(def);
  },
};

// 环境端口的 read:没有服务可交,交一个绑在读它的 fiber 上的能力。events 交发射器 { emit(name, ...args) },
// 载荷在调用期发宿主事件 (原插件的 ctx.emit);读它的 fiber 卸载后调用即抛错,与载荷闭包的作废一致。
// 发出的事件对别的插件 (含 EDSL 插件的 on) 是外部输入,演算里就是事件序列里的一项,不改生命周期。
// pluginConfig 交读它的 fiber 所在的根插件收到的 Cordis 配置 (条目的 config) 的一份拷贝: 配置是外部世界的一部分,
// 读它是外部读取 (10.35); 改了配置 Cordis 重启根插件, 即换了世界. spawn 出的子 fiber 没有自己的配置, 读到 {}.
// liveConfig 交 { current() }: 调用期取同一个 config 对象当时的值 (loader 就地提交 volatile 字段, 引用取出值).
// entryId 交条目的 id: 条目的标识也是外部世界的一部分, 换了条目即换了世界.
const plainConfig = (v) => {
  if (v !== null && typeof v === "object" && typeof v.get === "function" && !Array.isArray(v)) return plainConfig(v.get());
  if (Array.isArray(v)) return v.map(plainConfig);
  if (v !== null && typeof v === "object") return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, plainConfig(x)]));
  return v;
};
const reads = {
  pluginConfig(_, _ctx, config) {
    return structuredClone(plainConfig(config ?? {})); // volatile 字段是引用 (带 get), 取出值再拷贝
  },
  // entryId 交读它的 fiber 所在的 loader 条目的 id (沿父 fiber 找); 没有 loader (测试里) 或找不到时为 null
  entryId(_, ctx) {
    let entries = [];
    try { entries = [...(ctx.get("loader")?.entries?.() ?? [])]; } catch { /* 没有 loader */ }
    for (let f = ctx.fiber, n = 0; f && n < 64; f = f.parent?.fiber, n++) {
      const e = entries.find((x) => x.fiber && x.fiber.uid === f.uid); // 按 uid 比: 经 ctx 取到的 fiber 可能是代理
      if (e) return e.options?.id ?? null;
    }
    return null;
  },
  liveConfig(_, ctx, config) {
    return Object.freeze({
      current() {
        if (ctx.fiber?.uid === null) throw new Error("liveConfig: read after the reading fiber was disposed");
        return plainConfig(config ?? {});
      },
    });
  },
  events(_, ctx) {
    return Object.freeze({
      emit(name, ...args) {
        if (ctx.fiber?.uid === null) throw new Error(`events: emit ${name} after the reading fiber was disposed`);
        return ctx.emit(name, ...args);
      },
    });
  },
};
for (const key of Object.keys(reads))
  if (!table.ports[key]?.read || table.ports[key].service !== null) throw new Error(`dsh.js: ${key} is not an ambient read port`);

for (const [key, meta] of Object.entries(table.ports)) {
  if (meta.layer) continue; // 层目标,见上
  if (meta.put && !puts[key]) throw new Error(`dsh.js: port ${key} has put shapes but no register API`);
  definePort("dsh", key, {
    service: meta.service,
    shapes: meta.put ?? null,
    put: meta.put ? puts[key] : undefined,
    read: meta.read ? reads[key] ?? ((service) => service) : undefined,
  });
}
for (const key of Object.keys(puts))
  if (!table.ports[key]?.put) throw new Error(`dsh.js: ${key} is not a put port in hosts/dsh.json`);

const scopedTools = (agentCtx) => agentCtx?.get?.("tools") ?? agentCtx?.tools;
const scopePuts = {
  agent: {
    restrict(agentCtx, value) { return scopedTools(agentCtx).restrict(value); },
  },
};
const scopeLife = {
  agent: {
    ctxOf: (agent) => agent?.ctx,
    alive: (agent) => agent?.ctx !== undefined && agent.ctx.fiber?.uid !== null,
    onEnd: (ctx, agent, end) => ctx.on("agent/disposed", (p) => { if (p?.agent === agent) end(); }),
    // each (edsl/PROTOTYPE.md 10.44): 现有的 agent 由 agents 服务列出 (宿主的基础设施, 不算程序的依赖; 不在即没有),
    // 新的 agent 由 agent/created 报告
    list: (ctx) => ctx.get("agents")?.list?.() ?? [],
    appear: (ctx, cb) => ctx.on("agent/created", (p) => { if (p?.agent) cb(p.agent); }),
    entry: (ctx, agent) => ({ preset: presetOf(ctx, agent) }),
    changed: (ctx, agent, cb) => ctx.on("session/event", (session) => { if (session !== undefined && session === agent?.session) cb(); }),
  },
};
// agent 当前的预设 (见上面"条目"): 取不到的一步跳过, 都取不到是 null
function presetOf(ctx, agent) {
  const str = (x) => (typeof x === "string" && x !== "" ? x : null);
  const tryGet = (f) => { try { return str(f()); } catch { return null; } };
  return tryGet(() => ctx.get("agentPresets")?.composedPreset?.(agent.ctx))
    ?? tryGet(() => ctx.get("sessionProjections")?.stateOf?.(agent.session, "agentPreset"))
    ?? tryGet(() => agent.session?.header?.agentPreset);
}
for (const [name, meta] of Object.entries(table.scopes)) {
  const ports = {};
  for (const [key, pm] of Object.entries(meta.ports)) {
    if (!scopePuts[name]?.[key]) throw new Error(`dsh.js: scope port ${name}.${key} has no register API`);
    ports[key] = { service: null, shapes: pm.put, put: scopePuts[name][key] };
  }
  defineScope("dsh", name, { ...scopeLife[name], ports, name, mount: meta.mount === true });
}

// dsh 的世界 (外部读取的回答, edsl/PROTOTYPE.md 10.20、10.21、10.57、10.58): 显示环境、环境变量, world.js 的读文件与读设置, 以及工具表.
//   { kind: "tools", prefix? }  当前登记的工具名 (tools.getAll() 的 name, 去重排序), 给了 prefix 只要以它开头的
// 读设置与工具表要宿主的服务, 从提问的 fiber 的 ctx 取 (适配层把 ctx 作为第三个参数交来).
// watch 给 observe 用 (持续的外部读取, 10.58): setting 在 loader 发出 loader/config-update (条目的配置改动落到树上) 与任一 fiber
// 的状态变化 (internal/status: 被改的条目重启之后, describe 才读得到新值) 时通知, tools 在 tools 服务发出 tools/change 时通知.
// 通知只是"可能变了": 运行时重新问, 回答没变就不重载, 所以自己的重载引起的 internal/status 不会循环. 监听挂在提问的 fiber 上,
// 随它卸载摘下, 也随取消订阅摘下. 别的请求不通知.
const world = require("./world.js");
function service(ctx, name) {
  try { return ctx?.get(name) ?? null; } catch { return null; }
}
function toolNames(req, tools) {
  for (const k of Object.keys(req)) if (k !== "kind" && k !== "prefix") throw new Error(`tools: unknown field ${k}`);
  if (req.prefix !== undefined && typeof req.prefix !== "string") throw new Error("tools: prefix must be a string");
  if (!tools || typeof tools.getAll !== "function") throw new Error("tools: the host has no tools service");
  const names = new Set(tools.getAll().map((t) => t.name).filter((n) => typeof n === "string"));
  return [...names].filter((n) => req.prefix === undefined || n.startsWith(req.prefix)).sort();
}
function dshWorld(component, req, ctx = null) {
  if (req === null || typeof req !== "object") return undefined;
  if (req.kind === "display")
    return process.platform !== "linux" || Boolean(process.env.DISPLAY || process.env.WAYLAND_DISPLAY);
  if (req.kind === "env" && typeof req.name === "string") return process.env[req.name] ?? null;
  if (req.kind === "tools") return toolNames(req, service(ctx, "tools"));
  return world.answer(req, { settings: service(ctx, "settings") });
}
const WATCH = { setting: ["loader/config-update", "internal/status"], tools: ["tools/change"] };
dshWorld.subscribe = (_component, req, notify, ctx) => {
  const evs = req && WATCH[req.kind];
  if (!evs || !ctx) return undefined;
  const offs = evs.map((ev) => ctx.on(ev, () => notify()));
  return () => { for (const off of offs) off(); };
};
useWorld(dshWorld);

// 持久数据落盘 (edsl/PERSIST.md 3.4, runtime/cordis.js 的 useDataWriter): dsh 的 loader 不把 bundle 层插入的条目的改动写回磁盘,
// settings 写配置走的是 configEditor.edit(条目, change): 在 profile 的 cordis.patch.yml 里写这个条目的 config, 再让 loader
// reconcile (条目带着新配置重启, 与 fiber.update 的写即重启同一个结果)。这里同样写, 只改 edslData 一项。宿主没有 configEditor
// (桩宿主、别的 profile) 或条目不归 loader 管时交回 undefined, 退回 fiber.update
useDataWriter((fiber, config, ctx) => {
  let editor;
  try { editor = ctx.get?.("configEditor"); } catch { editor = undefined; }
  const row = fiber.entry;
  if (!editor || typeof editor.edit !== "function" || !row) return undefined;
  return editor.edit(row, (raw) => ({ ...(raw ?? {}), edslData: structuredClone(config.edslData) }));
});

module.exports = { dshWorld };
