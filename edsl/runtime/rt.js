"use strict";
// rt.js — 演算语义的 JS 运行时(垫片)。生成的插件只调用这里的指令构造子 I.*。
//
// 与 Cordis 的差别正是 edsl/EDSL.md 第 2 节的表:
//   - 撤销栈按 LIFO 串行执行(不是 Promise.all);
//   - Put 按令牌撤回(不是按回调身份);
//   - 插件体是生成器,每个 yield 是一个原子操作,两次 yield 之间都可以放弃加载;
//   - 只能访问声明过的键。
//
// 服务只有贡献模型一种形状(docs/extensions/OPLIB.md):冻结部分 F + 贡献多重集 C。
// 运行时扩展了核心演算之外的几样东西:可选依赖(Ext/Optional.v)、资源(errors/Resource.v)、
// 失败按视图记录(errors/ViewFail.v)、restart(O-Restart)。
// 与外部世界的边界(EDSL.md 5.2):载荷闭包惰性构造(I.lazy),贡献出去的闭包随撤销作废(seal)。
// 可选的模块闸门(gate.js,PROTOTYPE.md 10.22)在运行时按载荷 lint 的同一张表拒绝载荷 require 效应模块。
// 分层(docs/extensions/LAYERS.md,layers.js):声明了宿主的插件,put 到宿主声明的层目标(端口表里带 layer 的端口)时,
// 往目标的所有者加一层,撤销即删这一层;层目标不是服务,不进 target。

const path = require("path");
const layers = require("./layers.js");
const gate = require("./gate.js");

// ---------------------------------------------------------------- 指令
const I = {
  read: (key) => ({ op: "read", key }),
  readOpt: (key) => ({ op: "readOpt", key }),
  put: (key, value) => ({ op: "put", key, value }),
  provide: (key, value) => ({ op: "provide", key, value }),
  spawn: (plugin) => ({ op: "spawn", plugin }),
  // 挂进作用域实例的上下文(edsl/PROTOTYPE.md 10.59):演算里与 spawn 相同(子 fiber 的程序、依赖、秩、撤销都一样),只能在带作用域的
  // 子 fiber 里。区别只在宿主:适配层把子 fiber 挂在作用域实例的上下文上(dsh 的 agent.ctx.plugin),它经端口登记的东西落到
  // 那个实例的服务上。rt.js 里没有宿主的上下文:只查位置,子 fiber 像根 fiber 一样自己解析依赖(不继承父 fiber 的选择,
  // 也看不到父链上的私有提供),生命仍挂在父 fiber 的撤销栈上
  mount: (plugin) => ({ op: "spawn", plugin, mount: true }),
  // scope(可选):{ name, of, ports }。带作用域的反应(交集生命期,EXTENSIONS.md 第 3 节):子 fiber 按事件
  // 载荷实例化(I-React n i e),另外依赖作用域实例的条目键 `${name}#${of(载荷)}`;处理器里 put 到 ports 中的
  // 名字,落到这个条目上(演算的编码:Restrict a 依赖 entry a,在 a 的注册表里登记一项)。于是作用域实例
  // 与插件任一方结束,效应都撤销;且守卫 held 保证效应撤销之前,作用域实例一项也不撤销。
  on: (event, handler, scope = null) => ({ op: "on", event, handler, scope }),
  // 按实例集合挂子 fiber(edsl/PROTOTYPE.md 10.34):scope 是 { name, ports }。对作用域 name 现有的每个实例 i
  // (导出名 `${name}#${i}` 有可见的提供者)维持一个子 fiber,程序是 handler(i),同 on 的作用域子 fiber 依赖条目键
  // `${name}#${i}`,put 到 ports 的落在那个条目上。语义是一个按实例编号的组件族 i ↦ handler(i) 全体装上:实例不在
  // 的成员依赖缺席,停在 Inactive,看不见;运行时只在实例出现时才把成员实化出来(成员之后一直留着,实例再出现时
  // 重新加载)。与 on 的区别是按电平而不是按边沿:插件之后才装、事件早已发过的实例也有成员。按谓词挑实例写在
  // 成员的程序里:读条目键的冻结值,条件不满足就什么也不做;实例的数据变了是条目键重新提供,成员随之重新加载。
  each: (scope, handler) => ({ op: "each", scope, handler }),
  // 子 fiber 所在实例的条目的冻结值(edsl/PROTOTYPE.md 10.49):只在带作用域的子 fiber(each 的成员、on 的作用域子 fiber)
  // 里,读的是它依赖的条目键 `${name}#${i}`。条目键是它的依赖,总在场;读它与 read 那个键相同(恒等逆,不入栈)
  entry: () => ({ op: "entry" }),
  // 发出事件(edsl/EDSL.md 第 18 节,docs/properties/PROPERTIES.md 4.1):演算里不是程序的操作,是运行时在这一刻替环境给出的一串
  // O-React(Events.v 的 emit_labels):每个 Active、没有被处置、挂了这个事件处理器的 fiber,每挂一次起一个反应子 fiber。
  // 载荷冻结。发出者自己在加载,收不到自己的事件
  emit: (event, value) => ({ op: "emit", event, value }),
  // 持久数据(edsl/PERSIST.md):data 交出根这一段生命的数据(冻结);updateData 写即更新(R2):按根的 #:data 校验,
  // 通不过丢掉这次写入,与当前相同什么也不做,否则记下并重启根(演算里是根的 IDis; IIns (c, d'),PROPERTIES.md 4.4.1)
  data: () => ({ op: "data" }),
  updateData: (patch) => ({ op: "updateData", patch }),
  resource: (mod, args) => ({ op: "resource", mod, args }),
  // 外部读取(errors/Async.v 的 EExt):向外部世界问请求 req,按回答继续;外部拒绝时加载失败(种类 external)
  ext: (req) => ({ op: "ext", req }),
  // 持续的外部读取(edsl/PROTOTYPE.md 10.58):同 ext,另外让世界在回答变了时通知(world.subscribe),运行时随即对这个组件 reconfigure:
  // 重新问,回答变了的才重载(errors/theories/Reconfigure.v)。世界不会通知的(没有 subscribe)就与 ext 相同
  observe: (req) => ({ op: "ext", req, watch: true }),
  fail: (why) => ({ op: "fail", why }),
  // 局部 catch(edsl/FREER.md 第 22 节,theories/Ext/Catch.v):只在 freer 程序里。{ op: I.try(handler), next: () => 主体 } 开一个
  // 选择点,主体走完交出 I.endTry() 关掉它。主体中途失败(程序失败或操作失败)时,撤到选择点,从 handler 继续(handler 也是节点)。
  // 两条都不是演算的步:由 freerGen 在交出下一条指令之前处理掉
  try: (handler) => ({ op: "try", handler }),
  endTry: () => ({ op: "endTry" }),
  // fiber 内的并发(edsl/FREER.md 第 25 节,theories/Ext/Par.v):只在 freer 程序里。{ op: I.par([a, b, ...]), next: () => 之后 }
  // 把几个分支(都是节点,走到 { done: true })交错着走,全走完再接 next。每个 fiber 上真的交错:每步挑一个分支走一条
  // 指令,某个分支在等外部回答(ext、异步获取)时别的分支照走;撤销栈共用。分支里嵌套的 par 依次走各分支。
  // 一次加载走出的交错是一个顺序程序;演算里是这个根在 Inactive 时换成了这个交错(Par.v 的 ps_pick)
  par: (branches) => ({ op: "par", branches }),
  // 加载中途等待(edsl/FREER.md 第 26 节):读一个键,它不在视图里时不失败,fiber 停在这条指令上(仍是 Loading,但不算在加载:
  // 耐心调度照样开始别的 fiber)。键出现即视图变了:根 freer fiber(提供东西的也是)只撤掉碰过它的项、从撤到的地方续上
  // (theories/Ext/RewindOpt.v 的 ro_grow:Rewind.v 的 es_done、es_resume 加上换在场集,不必声明 rewind),别的照常卸载、重新加载。
  // 演算里它就是对可选键的 read,只是运行时不在键缺席时走这一步(不走的步不改变什么)
  await: (key) => ({ op: "await", key }),
  // 载荷闭包:加载时不运行任何载荷代码(连 require 也不做),宿主第一次调用时才构造。
  // 所以加载过程中载荷的效应为零,外部世界影响不了控制流;对它做条件判断只能得到常量
  // (函数恒为真,=== 恒为假)。
  // 参数中的资源句柄(见 handle)在构造时换成资源本身。
  lazy: (p, args) => {
    let f = null;
    return (...a) => (f ??= load(p, "closure")(...args.map(forClosure)))(...a);
  },
};

// 资源句柄:resource 指令的结果。句柄是不透明的冻结对象,不含资源的任何信息,只由程序决定
// (哪次 resource 得到哪个句柄),所以把它交回程序不会让外部世界进入控制流。程序只能把它作为参数
// 交给载荷(I.lazy 的参数、别的 resource 的参数),载荷在构造时取到资源本身。资源释放之后句柄作废,
// 再构造即抛错。因为句柄只能在 resource 之后用到,用到它的 put 必然更晚入栈、更早撤销,
// 所以闭包作废总在资源释放之前:这就是载荷闭包随插件卸载而关闭的调用期作用域(EDSL.md 5.2)。
const handles = new WeakMap();
let handleSeq = 0;
// mod:获取它的模块;原语给出的资源(pub、调用期作用域)是运行时自己的对象,资源模块给出的是逃生口自己的(见 hardenOwned)
function handle(value, mod = null) {
  // 调用期引用自己就是句柄:它的内容全是常量函数,程序读它得不到服务的信息;写在 record 里交给载荷时也不必再拆 (见 refs)
  const h = refs.has(value) ? value : Object.freeze(Object.create(null));
  handles.set(h, { value, mod, id: handleSeq++, live: true, prim: mod !== null && Object.values(prims).includes(mod) });
  return h;
}
function release(h) {
  const e = handles.get(h);
  if (!e) return;
  e.live = false;
  sources.delete(`<source#${e.id}>`);
  // 作为来源时的订阅随资源释放取消 (记住的回答比资源活得久, 见 withSources)
  for (const u of [...(e.unsubs ?? [])]) { try { u(); } catch (_) { /* 只是多一次通知 */ } }
  e.unsubs = null;
}

// 资源作来源(edsl/PROTOTYPE.md 10.61):外部读取 { kind: "source", of: 句柄, key? } 由句柄背后的资源模块作答,模块给出
// read(资源, key) -> 数据,可选 subscribe(资源, key, notify) -> 取消订阅。资源模块的状态对演算是外部世界的一部分(与宿主的
// 工具表同类),所以回答照旧按(组件, 请求)记住,observe 照旧在通知后 reconfigure。请求里的句柄换成 "<source#号>" 再进
// 规范序列化:句柄没有内容,号由运行时按获取的次序发,只区分是哪一次获取。资源释放即不再作答(拒绝)。
const sources = new Map(); // "<source#号>" -> handles 的条目
function sourceReq(req) {
  if (req === null || typeof req !== "object" || req.kind !== "source") return req;
  for (const k of Object.keys(req)) if (!["kind", "of", "key"].includes(k)) throw new Error(`source: unknown field ${k}`);
  const e = req.of !== null && typeof req.of === "object" ? handles.get(req.of) : undefined;
  if (!e) throw new Error("source: of is not a resource handle");
  if (!e.live) throw new Error("source: resource already released");
  if (e.prim || typeof e.mod?.read !== "function") throw new Error("source: the resource module has no read");
  const ref = `<source#${e.id}>`;
  sources.set(ref, e);
  return req.key === undefined ? { kind: "source", of: ref } : { kind: "source", of: ref, key: req.key };
}
// 来源已释放(那次获取已撤销):记住的这个回答属于死掉的获取,reconfigure 不再重问它
const staleSource = (req) => req?.kind === "source" && !sources.has(req.of);
// 条目配置 (x <- read config):请求 { kind: "pluginConfig", fields: [[名字, 类型, 默认值?], ...] }。按声明校验整份配置,交回恰好这些
// 字段的记录;缺席 (undefined 或 null) 取默认值,没有默认值的必填。不合即抛错 (外部拒绝),一次列出全部问题。没声明的字段不管。
// 错误里只写值的种类,不写值:填错地方的可能是密钥,而错误会进日志
const kindOf = (v) => (Array.isArray(v) ? `list of ${[...new Set(v.map(kindOf))].join("/") || "nothing"}` : v === null ? "null" : typeof v);
const typedConfig = (req) => req?.kind === "pluginConfig" && Array.isArray(req.fields);
function checkConfig(fields, all) {
  const src = all ?? {};
  if (typeof src !== "object" || Array.isArray(src)) throw new Error("config: must be a record");
  const out = {}, bad = [];
  for (const f of fields) {
    const [n, ty] = f, v = Object.hasOwn(src, n) ? src[n] : undefined;
    if (v === undefined || v === null) { if (f.length > 2) out[n] = f[2]; else bad.push(`${n} is missing (${ty})`); }
    else if (dataTypeOk(ty, v)) out[n] = v;
    else bad.push(`${n} must be ${ty}, got ${kindOf(v)}`);
  }
  if (bad.length) throw new Error(`config: ${bad.join("; ")}`);
  return out;
}
// 包一层世界:来源请求由资源模块作答,带声明的条目配置先向 world 要整份再校验,其余交给 world(可以为 null)
function withSources(world) {
  const w = (name, req, ctx) => {
    if (typedConfig(req)) {
      const all = world ? world(name, { kind: "pluginConfig" }, ctx) : undefined;
      if (all === undefined) throw new Error("config: the world has no plugin config");
      return typeof all?.then === "function" ? all.then((v) => checkConfig(req.fields, v)) : checkConfig(req.fields, all);
    }
    if (req?.kind !== "source") return world ? world(name, req, ctx) : undefined;
    const e = sources.get(req.of);
    if (!e || !e.live) throw new Error("source: resource already released");
    const v = e.mod.read(e.value, req.key ?? null);
    return v === undefined ? null : v;
  };
  w.subscribe = (name, req, notify, ctx) => {
    if (req?.kind !== "source") return typeof world?.subscribe === "function" ? world.subscribe(name, req, notify, ctx) : undefined;
    const e = sources.get(req.of);
    if (!e || !e.live || typeof e.mod.subscribe !== "function") return undefined;
    const u = e.mod.subscribe(e.value, req.key ?? null, notify);
    if (typeof u !== "function") return undefined;
    (e.unsubs ??= new Set()).add(u);
    return () => { e.unsubs?.delete(u); u(); };
  };
  return w;
}
function unwrap(a) {
  const e = a !== null && typeof a === "object" ? handles.get(a) : undefined;
  if (!e) return a;
  if (!e.live) throw new Error("resource already released");
  return e.value;
}

// 载荷:相对 edsl/ 目录解析。载荷只拿到参数,拿不到运行时。payload("p") 是生成的代码引用资源模块的写法
// (resource 指令的模块),I.lazy 引用的是闭包载荷;加载前把角色告诉模块闸门(gate.js,edsl/PROTOTYPE.md 10.22)。
// 闸门默认不开:useGate() 打开,或环境变量 EDSL_GATE=1 在这里打开。
// EDSL_SES=1(要先 lockdown,见 test/ses/lockdown.cjs):闭包载荷改在 SES Compartment 里加载(compartment.js,10.24)。
const root = path.resolve(__dirname, "..");
const ses = process.env.EDSL_SES === "1" ? require("./compartment.js") : null;
function load(p, role) {
  const file = path.resolve(root, p);
  gate.enter(file, role);
  if (ses && role === "closure") return ses.loadClosure(file);
  return require(file);
}
const payload = (p) => load(p, "resource");

// 闭包载荷构造时拿到的参数:句柄换成资源;资源模块的资源原样交出(它是逃生口自己的有状态对象,如 pet 的 engine,
// 冻结它等于冻结逃生口的内部状态,载荷义务 5.2 管它),其余的 hardenOwned
function forClosure(x) {
  const e = x !== null && typeof x === "object" ? handles.get(x) : undefined;
  const v = unwrap(x);
  return e && !e.prim ? v : hardenOwned(v);
}

// EDSL_SES=1:交给闭包载荷构造的参数先 harden(docs/research/isolation.md 课题 2 第 3 步,edsl/PROTOTYPE.md 10.24)。参数来自程序:
// 字面量、F 里的值、事件载荷、原语的资源(原语交出的 pub、调用期作用域的 api)。harden 的是运行时自己的对象图:
// 原型是 null 或已被 lockdown 冻结(内建原型)的对象与函数,连同它们的属性值,传递地冻结,所以一个载荷改不了别的载荷
// 也拿到的对象(包括函数对象上的属性)。原型没有冻结的对象是宿主或 Node 的(子进程的 stdin/stdout 流、宿主插件的事件
// 载荷),不冻结也不往里走:冻结它们会连带冻结 Node 的原型(Writable.prototype 等),宿主自己就坏了。这是剩下的口子,
// 由这些对象自己的接口兜着(流只能读写)。不在 SES 下时什么也不做(冻结只在 lockdown 之后才是 harden)。
function hardenOwned(x, seen = new Set()) {
  if (!ses || x === null || (typeof x !== "object" && typeof x !== "function") || seen.has(x)) return x;
  const proto = Object.getPrototypeOf(x);
  if (proto !== null && !Object.isFrozen(proto)) return x; // 宿主或 Node 的对象
  seen.add(x);
  Object.freeze(x);
  for (const k of Reflect.ownKeys(x)) {
    const d = Object.getOwnPropertyDescriptor(x, k);
    if ("value" in d) hardenOwned(d.value, seen);
    else { hardenOwned(d.get, seen); hardenOwned(d.set, seen); }
  }
  return x;
}
const useGate = () => gate.useGate();
if (process.env.EDSL_GATE === "1") useGate();

// 原语(edsl/PRIMITIVES.md):成对的 acquire/release,写在程序里是 (resource interval ms f)。与载荷模块的
// resource 走同一条路(入撤销栈、交回不透明句柄、释放失败记为泄漏),区别在逆由这里给出、审一次,不再是
// 载荷义务。原语的逆都是贡献式的:acquire 造出一个只属于自己的新东西,release 只销毁它,与别人同时做什么
// 无关(Services/Tiers.v:这样的服务既可撤销又可合流)。前端在展开期/类型上检查原语名与参数个数。
//
//   interval ms f   每 ms 毫秒调用一次 f;release 停止。
//   timeout  ms f   ms 毫秒后调用一次 f;release 时若还没到就取消。到了之后撤销栈上的这一项照旧留着,
//                   release 什么也不做(与 Cordis 的 ctx.timeout 不同,它到时即从 fiber 上摘下)。
//
// f 通常是载荷闭包(I.lazy),第一次到时才构造。release 先作废、再清除计时器,所以即使宿主已把这次回调
// 排进队列,release 之后它也不会运行。回调抛错不捕获,与 dsh 的 TimerService 相同。
// clock 是计时器的来源,测试可以换成假的(useClock)。
let clock = { setTimeout, clearTimeout, setInterval, clearInterval };
function useClock(c) { const old = clock; clock = c; return () => { clock = old; }; }
function timerArgs(name, ms, f) {
  if (typeof ms !== "number" || !Number.isFinite(ms) || ms < 0) throw new Error(`${name}: bad delay ${ms}`);
  if (name === "interval" && ms === 0) throw new Error("interval: delay must be positive");
  if (typeof f !== "function") throw new Error(`${name}: handler is not a function`);
}
// 资源自己结束即所在 fiber 外部失败(edsl/PROTOTYPE.md 10.56):process、worker、connect 带选项 crash #t 时,进程或线程自己退出、
// 连接断开且不再重连,都报给获取它的 fiber(Manager.crash,适配层同名),fiber 按外部失败卸载,失败对这个视图有效
// (errors/ViewFail.v)。获取时运行时用 withCrash 交出"所在 fiber 的失败入口";acquire 当场取走(takeCrash),之后的
// 回调只在资源还没释放时才报。调用期作用域(c.process 之类)里没有所在 fiber,带 crash 即获取被拒。
let crashOwner = null;
let ownerActive = null; // 获取时所在的 fiber 是不是 Active (原语 cell 取走);调用期作用域里没有,为 null
function withCrash(cb, fn, active = null) {
  const old = crashOwner, oldActive = ownerActive;
  crashOwner = cb; ownerActive = active;
  try { return fn(); } finally { crashOwner = old; ownerActive = oldActive; }
}
function takeCrash(name, opts) {
  if (opts.crash === undefined || opts.crash === false) return null;
  if (opts.crash !== true) throw new Error(`${name}: crash must be a boolean`);
  if (crashOwner === null) throw new Error(`${name}: crash needs an owning fiber (not available in a call scope)`);
  const cb = crashOwner;
  let done = false;
  return (why) => { if (!done) { done = true; cb(`${name} ${why}`); } };
}

// 调用期引用(edsl/PARTS.md 第 3 节):(l <- resource cell) 得到一个空的单元格,(resource cell-set l v) 把服务放进去。
// 前端把头部的 #:late (k) 展开成它们:单元格归外层,读 k 的子 fiber 放,服务走了即清空。载荷拿到的引用有两个方法:
//   get()      此刻的服务;单元格关着或空着时 undefined
//   forward()  转发对象:每次访问属性时取此刻的服务,不在时抛 unavailable。给构造时就把服务存下的代码用
// 单元格只在取得它的 fiber 是 Active 时开着:加载期间一律取不到,不管服务此刻在不在,所以加载的结果与服务来得早晚无关;
// 卸载一开始也就关上。(resource cell l) 是 l 的一个视图,归现在这个 fiber:两边都 Active 才取得到。块捕获了引用时前端插入它,
// 不然块的 acquire 能经外层(早已 Active)的单元格取到服务。
// 两个方法都是常量:程序对引用写 field、present?、eq?,结果与服务无关,所以它进不了控制流(前端另外在展开期拦,只为报错清楚)。
// 逆是贡献式的:cell 释放只关掉自己造的单元格,cell-set 释放只清掉自己放进去的那一个;已经放着时再放即拒绝,不覆盖。
const refs = new WeakMap(); // 引用 -> { active, closed, slot, src }
function openCell(src) {
  if (ownerActive === null) throw new Error("cell: needs an owning fiber (not available in a call scope)");
  if (src !== undefined && !refs.has(src)) throw new Error("cell: not a call-time reference");
  const st = { active: ownerActive, closed: false, slot: null, src: src ?? null };
  const get = () => {
    if (st.closed || !st.active()) return undefined;
    return st.src ? st.src.get() : st.slot?.value;
  };
  const fwd = new Proxy(Object.freeze(Object.create(null)), {
    get(_, p) {
      const s = get();
      if (s === undefined) {
        if (typeof p === "symbol" || p === "then") return undefined; // 打印、await 转发对象本身不算用服务
        throw new Error(`unavailable: the call-time service is not there (reading ${p})`);
      }
      const v = s[p];
      return typeof v === "function" ? v.bind(s) : v;
    },
    has(_, p) { const s = get(); return s !== undefined && p in Object(s); },
  });
  const ref = Object.freeze({ get, forward: () => fwd });
  refs.set(ref, st);
  return ref;
}
function fillCell(ref, value) {
  const st = refs.get(ref);
  if (!st || st.src) throw new Error("cell-set: not a cell");
  if (value === null || value === undefined) throw new Error("cell-set: no service");
  if (st.closed) throw new Error("cell-set: cell released");
  if (st.slot) throw new Error("cell-set: already set");
  st.slot = { value };
  return { st, slot: st.slot };
}

// 每个原语还声明它在调用期作用域里的样子 (scope, edsl/PRINCIPLES.md P5), 作用域的方法由这张表生成 (openScope):
//   scope: false      不进作用域
//   async             acquire 交回 promise, 兑现时作用域已关就立即释放并拒绝
//   end(h)            资源自己结束时兑现的 promise: 结束即移出作用域
//   token             交给载荷的是一个不透明令牌 (只能交回 c.release), 不是 h
//   wrap(args, drop)  获取前改写参数 (单次计时器到时即移出)
const prims = {
  interval: {
    acquire(ms, f) {
      timerArgs("interval", ms, f);
      const h = { live: true, clock };
      h.id = clock.setInterval(() => { if (h.live) f(); }, ms);
      return h;
    },
    release(h) { h.live = false; h.clock.clearInterval(h.id); },
    scope: { token: true },
  },
  timeout: {
    acquire(ms, f) {
      timerArgs("timeout", ms, f);
      const h = { live: true, clock };
      h.id = clock.setTimeout(() => { if (h.live) { h.live = false; f(); } }, ms);
      return h;
    },
    release(h) { h.live = false; h.clock.clearTimeout(h.id); },
    // 到时即移出作用域:回调先移出、再运行
    scope: { token: true, wrap: ([ms, f], drop) => [ms, () => { drop(); f(); }] },
  },
  process: {
    acquire(cmd, args, opts) { return spawnOwned(cmd, args, opts); },
    release(p) { killOwned(p); },
    scope: { end: (p) => p.exited },
  },
  calls: {
    acquire() { return openScope(); },
    release(c) { closeScope(c); },
    scope: false, // 子作用域经 c.within 开
  },
  cell: {
    acquire(src) { return openCell(src); },
    release(ref) { const st = refs.get(ref); st.closed = true; st.slot = null; },
    scope: false,
  },
  "cell-set": {
    acquire(ref, value) { return fillCell(ref, value); },
    release(h) { if (h.st.slot === h.slot) h.st.slot = null; },
    scope: false,
  },
  // 下面两个是异步获取:acquire 交回 promise,Manager 与适配层等回答再提交(见 Manager._run 的 resource)
  listen: {
    acquire(port, handler, opts) { return listenOwned(port, handler, opts); },
    release(s) { closeListen(s); },
    scope: { async: true },
  },
  connect: {
    acquire(url, opts) { return connectOwned(url, opts); },
    release(w) { closeConnect(w); },
    scope: { async: true, end: (w) => w.closed },
  },
  watch: {
    acquire(p, handler, opts) { return watchOwned(p, handler, opts); },
    release(w) { closeWatch(w); },
    scope: {},
  },
  worker: {
    acquire(p, opts) { return workerOwned(p, opts); },
    release(w) { stopWorker(w); },
    scope: { end: (w) => w.exited },
  },
  tcp: {
    acquire(port, handler, opts) { return tcpOwned(port, handler, opts); },
    release(s) { closeTcp(s); },
    scope: { async: true },
  },
  // 客户端原语 (edsl/PROTOTYPE.md 10.60): dom-node、dom-listen、dom-watch, 在不依赖 Node 的 dom.js 里, 获取时才读 globalThis.document.
  // 不进调用期作用域: 作用域管的是服务端工具与路由的调用期
  ...Object.fromEntries(Object.entries(require("./dom.js")).map(([k, v]) => [k, { ...v, scope: false }])),
};

// 裸 TCP 服务器:(s <- resource tcp port handler [opts])。与 listen 相同,只是不经 HTTP:每个进来的连接交给
// handler(socket)(net.Socket,宿主的对象,不冻结),通常是载荷闭包,第一个连接到来时才构造。端口号是登记名,
// 与 listen 共用操作系统的端口空间,被占即获取被拒;opts 只有 host(IP 字面量,默认 127.0.0.1)。释放 = 停止监听,
// 并销毁所有还开着的连接;释放之后到来的连接直接销毁。载荷经句柄拿到 { port, host }。
const tcps = new WeakMap();
function tcpOwned(port, handler, opts = {}) {
  if (!Number.isInteger(port) || port < 0 || port > 65535) throw new Error(`tcp: bad port ${port}`);
  if (typeof handler !== "function") throw new Error("tcp: handler is not a function");
  if (opts === null || typeof opts !== "object") throw new Error("tcp: options must be a record");
  for (const k of Object.keys(opts)) if (k !== "host") throw new Error(`tcp: unknown option ${k}`);
  const host = opts.host ?? "127.0.0.1";
  if (typeof host !== "string" || net.isIP(host) === 0) throw new Error(`tcp: host must be an IP literal, got ${host}`);
  const st = { server: null, sockets: new Set(), live: true };
  st.server = net.createServer((s) => {
    if (!st.live) { s.destroy(); return; }
    st.sockets.add(s);
    s.on("close", () => st.sockets.delete(s));
    s.on("error", () => {});
    handler(s);
  });
  return new Promise((resolve, reject) => {
    const fail = (e) => reject(new Error(`tcp: ${host}:${port} ${e.code ?? e.message}`));
    st.server.once("error", fail);
    st.server.listen(port, host, () => {
      st.server.removeListener("error", fail);
      st.server.on("error", () => {});
      const pub = Object.freeze({ port: st.server.address().port, host });
      tcps.set(pub, st);
      resolve(pub);
    });
  });
}
function closeTcp(pub) {
  const st = tcps.get(pub);
  if (!st || !st.live) return;
  st.live = false;
  st.server.close();
  for (const s of st.sockets) s.destroy();
  st.sockets.clear();
}

// 监听端口的 HTTP 服务器:(s <- resource listen port handler [opts])。获取 = 在 host:port 上监听(port 为 0 时
// 由系统选),handler 是请求处理器(通常是载荷闭包,第一个请求到来时才构造);释放 = 停止监听,并销毁所有
// 还开着的连接(keep-alive 的、升级过的)。只 server.close() 不够:它只停止接受新连接,旧连接照样把请求交给
// 已经卸载的插件。
//
// 端口号是登记名(PRIMITIVES.md 第 1 节):两个插件要同一个固定端口时,由操作系统裁决,后来的获取被拒
// (EADDRINUSE),即演算里被拒的操作:fiber 失败,已获取的前缀照常释放。为此获取必须等绑定的结果,
// 是异步的:Node 的 listen 带 host 时先走 dns.lookup,同步时还不知道绑没绑上。
//
// opts 只有 host,只收 IP 字面量,默认 127.0.0.1:不经 DNS,默认不对局域网开放。载荷经句柄拿到
// { port, host, upgrade(fn) }:实际端口(回调 URL 要用)与登记升级处理器的入口(WebSocket 之类,只能登记一次)。
// 释放之后来的请求不再交给处理器,连接直接销毁。
const http = require("http");
const net = require("net");
const listens = new WeakMap(); // 交给载荷的对象 -> { server, sockets, live, upgrade }
function listenOwned(port, handler, opts = {}) {
  if (!Number.isInteger(port) || port < 0 || port > 65535) throw new Error(`listen: bad port ${port}`);
  if (typeof handler !== "function") throw new Error("listen: handler is not a function");
  if (opts === null || typeof opts !== "object") throw new Error("listen: options must be a record");
  for (const k of Object.keys(opts)) if (k !== "host") throw new Error(`listen: unknown option ${k}`);
  const host = opts.host ?? "127.0.0.1";
  if (typeof host !== "string" || net.isIP(host) === 0) throw new Error(`listen: host must be an IP literal, got ${host}`);
  const server = http.createServer();
  const st = { server, sockets: new Set(), live: true, upgrade: null };
  server.on("connection", (s) => { st.sockets.add(s); s.on("close", () => st.sockets.delete(s)); });
  server.on("request", (req, res) => { if (st.live) handler(req, res); else res.destroy(); });
  server.on("upgrade", (req, sock, head) => { if (st.live && st.upgrade) st.upgrade(req, sock, head); else sock.destroy(); });
  return new Promise((resolve, reject) => {
    const fail = (e) => reject(new Error(`listen: ${host}:${port} ${e.code ?? e.message}`));
    server.once("error", fail);
    server.listen(port, host, () => {
      server.removeListener("error", fail);
      server.on("error", () => {});
      const pub = Object.freeze({
        port: server.address().port, host,
        upgrade(fn) {
          if (typeof fn !== "function") throw new Error("listen: upgrade handler is not a function");
          if (st.upgrade) throw new Error("listen: upgrade handler already set");
          st.upgrade = fn;
        },
      });
      listens.set(pub, st);
      resolve(pub);
    });
  });
}
function closeListen(pub) {
  const st = listens.get(pub);
  if (!st || !st.live) return;
  st.live = false;
  st.server.close();
  for (const s of st.sockets) s.destroy();
  st.sockets.clear();
}

// 出站的 WebSocket 连接:(w <- resource connect url [opts])。获取 = 连上(open 之后才兑现;连不上即获取被拒,
// fiber 失败);释放 = 关闭连接。用运行时自带的 WebSocket(Node 22 起是全局的),没有它的运行时获取即失败。
// 载荷经句柄拿到 { url, protocol, send(data), on(event, f), closed, connected }:event 是 "message"(f 收到字符串或
// Buffer)、"close"(连接最终关闭,f 收到 { code, reason })或 "reconnect"(断开之后又连上,f 收到第几次连上);
// closed 在连接最终关闭时兑现 { code, reason };connected 是现在连着没有。拿不到 WebSocket 对象本身。
// 释放之后不再有消息交给载荷,send 即抛错;底层套接字在关闭握手完成(或超时)后释放。
// 获取超时:opts.timeout 毫秒(默认 10000)之内没连上,就放弃这次连接,获取被拒。在途的获取会挡住 fiber 的
// 卸载(Manager.step 的 loading),超时给这段等待一个上界。
//
// 对端断开(edsl/PROTOTYPE.md 10.56):
//   - 没有 reconnect 时连接就此关闭,撤销栈上的那一项照旧留着(与子进程自行退出相同);
//   - opts.reconnect 是 { delay, tries }(毫秒,默认 1000;次数,默认 5):断开后第 n 次尝试在 delay·2^(n-1) 毫秒后发起,
//     每次尝试同样有获取超时;连上即恢复(交给载荷的句柄不变,"reconnect" 监听器被调用),计数清零;tries 次都连不上
//     才算最终关闭。断开期间 send 抛错(connected 为假),不排队:要不要补发是载荷的事。重连是这一项资源内部的事,
//     不经撤销栈,不触发重载;释放时取消等着的尝试、关掉在途的连接;
//   - opts.crash #t:最终关闭即所在 fiber 外部失败(见 withCrash)。
const conns = new WeakMap();
const CONNECT_TIMEOUT = 10000;
function connectOwned(url, opts = {}) {
  if (opts === null || typeof opts !== "object") throw new Error("connect: options must be a record");
  for (const k of Object.keys(opts))
    if (k !== "timeout" && k !== "reconnect" && k !== "crash") throw new Error(`connect: unknown option ${k}`);
  const ms = opts.timeout ?? CONNECT_TIMEOUT;
  if (!Number.isInteger(ms) || ms <= 0) throw new Error(`connect: bad timeout ${ms}`);
  let retry = null;
  if (opts.reconnect !== undefined) {
    const r = opts.reconnect;
    if (r === null || typeof r !== "object") throw new Error("connect: reconnect must be a record");
    for (const k of Object.keys(r)) if (k !== "delay" && k !== "tries") throw new Error(`connect: reconnect has no option ${k}`);
    retry = { delay: r.delay ?? 1000, tries: r.tries ?? 5 };
    if (!Number.isInteger(retry.delay) || retry.delay <= 0) throw new Error(`connect: bad reconnect delay ${retry.delay}`);
    if (!Number.isInteger(retry.tries) || retry.tries <= 0) throw new Error(`connect: bad reconnect tries ${retry.tries}`);
  }
  if (typeof url !== "string" || !/^wss?:\/\//.test(url)) throw new Error(`connect: bad url ${url}`);
  if (typeof globalThis.WebSocket !== "function") throw new Error("connect: this runtime has no WebSocket");
  const crash = takeCrash("connect", opts);
  const c = clock;
  const st = { ws: null, live: true, up: false, timer: null, last: null, end: null, clock: c, listeners: { message: [], close: [], reconnect: [] } };
  let finish;
  const closed = new Promise((resolve) => { finish = resolve; });
  let ended = false;
  const end = (r) => {
    st.last = r;
    if (ended) return;
    ended = true;
    if (st.live) for (const f of st.listeners.close) f(r);
    finish(r);
    if (st.live && crash) crash(`closed (${r.code})`);
  };
  // 一次连接尝试:兑现为连上的 WebSocket,连不上或超时即拒绝。连上之后的消息与关闭接到 st 上
  const attempt = () => new Promise((resolve, reject) => {
    const ws = new globalThis.WebSocket(url);
    ws.binaryType = "arraybuffer";
    let opened = false, timedOut = false;
    const timer = c.setTimeout(() => {
      if (opened) return;
      timedOut = true;
      try { ws.close(); } catch (_) { /* 已经在关闭 */ }
      reject(new Error(`connect: ${url} timed out after ${ms} ms`));
    }, ms);
    ws.addEventListener("open", () => {
      c.clearTimeout(timer);
      if (timedOut || (st.ws !== null && !st.live)) { try { ws.close(1000); } catch (_) { /* 已经在关闭 */ } return; }
      opened = true;
      resolve(ws);
    });
    ws.addEventListener("error", () => {
      if (opened || timedOut) return;
      c.clearTimeout(timer);
      reject(new Error(`connect: cannot connect to ${url}`));
    });
    ws.addEventListener("message", (ev) => {
      if (!st.live || st.ws !== ws) return;
      const d = typeof ev.data === "string" ? ev.data : Buffer.from(ev.data);
      for (const f of st.listeners.message) f(d);
    });
    ws.addEventListener("close", (ev) => {
      if (!opened || st.ws !== ws) return;
      st.up = false;
      const r = Object.freeze({ code: ev.code, reason: ev.reason });
      if (!st.live || retry === null) { end(r); return; }
      redial(1, r);
    });
  });
  st.end = end;
  const redial = (n, last) => {
    st.last = last;
    if (!st.live) { end(last); return; }
    if (n > retry.tries) { end(last); return; }
    st.timer = c.setTimeout(() => {
      st.timer = null;
      if (!st.live) { end(last); return; }
      attempt().then((ws) => {
        if (!st.live) { try { ws.close(1000); } catch (_) { /* 已经在关闭 */ } end(last); return; }
        st.ws = ws; st.up = true;
        for (const f of st.listeners.reconnect) f(n);
      }, () => redial(n + 1, last));
    }, retry.delay * 2 ** (n - 1));
  };
  return attempt().then((ws) => {
    st.ws = ws; st.up = true;
    const pub = Object.freeze({
      url, protocol: ws.protocol, closed,
      get connected() { return st.live && st.up; },
      send(data) {
        if (!st.live) throw new Error("connect: connection released");
        if (!st.up) throw new Error("connect: disconnected");
        st.ws.send(data);
      },
      on(event, f) {
        if (!(event in st.listeners)) throw new Error(`connect: unknown event ${event}`);
        if (typeof f !== "function") throw new Error("connect: listener is not a function");
        st.listeners[event].push(f);
      },
    });
    conns.set(pub, st);
    return pub;
  });
}
function closeConnect(pub) {
  const st = conns.get(pub);
  if (!st || !st.live) return;
  st.live = false;
  if (st.timer !== null) { st.clock.clearTimeout(st.timer); st.timer = null; st.end(st.last); return; } // 断开着,在等下一次尝试
  try { st.ws.close(1000); } catch (_) { /* 已经在关闭 */ }
}

// 文件监视器:(w <- resource watch path handler [opts])。获取 = fs.watch(path),路径不存在时同步失败(ENOENT),
// 即获取被拒;释放 = 关闭监视器。handler 收到 (eventType, filename),eventType 是 "rename" 或 "change",
// 通常是载荷闭包,第一个事件到来时才构造。release 先作废、再关闭,所以宿主已经排进队列的事件在释放之后也不交给
// 处理器(与计时器相同)。opts 只有 recursive(布尔,默认 false):连子目录一起监视。
//
// 审计里的监视器问题(PRIMITIVES.md 第 1 节,dsh-remote 的 auto-push)是"放在私有 Map 里统一回收,不能单独撤":
// 这里每个监视器各是撤销栈上的一项,随所在 fiber 撤销。被监视的路径消失时(目录删掉),监视器只是不再有事件,
// 撤销栈上的那一项照旧留着,与子进程自行退出相同,不触发重载;监视器自己的错误吞掉(Node 不挂 error 监听会抛)。
// fs.watchFile(按间隔 stat 轮询)不收:同样的事可以用 watch 或计时器写。
const fsMod = require("fs");
const watchers = new WeakMap();
function watchOwned(p, handler, opts = {}) {
  if (typeof p !== "string" || p === "") throw new Error(`watch: bad path ${JSON.stringify(p)}`);
  if (typeof handler !== "function") throw new Error("watch: handler is not a function");
  if (opts === null || typeof opts !== "object") throw new Error("watch: options must be a record");
  for (const k of Object.keys(opts)) if (k !== "recursive") throw new Error(`watch: unknown option ${k}`);
  const recursive = opts.recursive ?? false;
  if (typeof recursive !== "boolean") throw new Error("watch: recursive must be a boolean");
  const st = { live: true, watcher: null };
  st.watcher = fsMod.watch(p, { recursive }, (eventType, filename) => {
    if (st.live) handler(eventType, filename === null ? null : String(filename));
  });
  st.watcher.on("error", () => {});
  const pub = Object.freeze({ path: p, recursive });
  watchers.set(pub, st);
  return pub;
}
function closeWatch(pub) {
  const st = watchers.get(pub);
  if (!st || !st.live) return;
  st.live = false;
  st.watcher.close();
}

// Worker 线程:(w <- resource worker path [opts])。获取 = 在新线程里运行脚本 path(与载荷一样相对 edsl/ 解析);
// 释放 = terminate()。opts 只有 data:交给线程的 workerData(程序里的数据,结构化克隆)。
//
// opts 是 data、limits 与 crash(edsl/PROTOTYPE.md 10.56):limits 是 Worker 的 resourceLimits(maxOldGenerationSizeMb、
// maxYoungGenerationSizeMb、codeRangeSizeMb、stackSizeMb,正数),超出即线程被 V8 终止(退出码 1,error 事件报
// ERR_WORKER_OUT_OF_MEMORY);crash #t 时线程自己退出即所在 fiber 外部失败(见 withCrash)。
//
// 获取是同步的:脚本不存在时当场被拒。不等 online:脚本不存在时 Node 也先发 online、再报 MODULE_NOT_FOUND,
// online 当不了"获取成功"的信号。脚本顶层抛错(线程起来之后才知道)时线程退出,撤销栈上的那一项照旧留着,
// 与子进程自行退出相同,不触发重载;载荷经 on("error") 与 exited 得知。
//
// 逆:terminate() 让线程尽快停下;线程拆除时,它自己的事件循环上的句柄(计时器、服务器与套接字、监视器、
// 嵌套的 Worker)一并关掉,所以线程里的效应不需要逐个登记。终止是请求:线程在下一个机会停下,句柄在拆除时关掉,
// 通常几十毫秒(与 process 原语的 SIGKILL 同理,release 不等)。逃出线程的不在逆之内:线程里起的子进程是操作系统
// 进程,terminate 之后照样活着:线程预加载 worker-children.js,把线程里起的子进程登记给主线程,释放时一并终止(10.56;
// POSIX 上只到子进程这一层,孙进程不在逆之内;收尸本是线程的事件循环的事,线程已拆,终止了的子进程留作僵尸,
// 直到宿主进程退出,它不再占用别的东西)。载荷 lint 仍对 Worker 脚本放行计时器、全局、模块级状态与顶层效应(它们都随线程
// 拆除),禁 child_process 与 cluster(lint.js 的 worker 角色);模块闸门开着时,线程里的这类 require 在运行时被拒
// (gate.js,线程以 --require 预加载 gate-worker.js)。
//
// 载荷经句柄拿到 { postMessage(v), on(event, f), exited }:event 是 "message"、"error"(f 收到错误信息)或
// "exit";exited 在线程退出时兑现退出码。拿不到 Worker 对象本身。释放之后不再有消息交给载荷,postMessage 即抛错。
const workerThreads = require("worker_threads"); // 调用时才取 Worker,测试可以换掉它
const workers = new WeakMap();
const LIMITS = ["maxOldGenerationSizeMb", "maxYoungGenerationSizeMb", "codeRangeSizeMb", "stackSizeMb"];
let workerSeq = 0;
// 线程的 execArgv:闸门开着时用 gate.workerOptions 给的(去掉了 ESM 预加载,带上 gate-worker.js),否则继承本进程的;
// 都再预加载 worker-children.js(登记线程里起的子进程)
function workerExecArgv() {
  const o = gate.workerOptions();
  return [...(o.execArgv ?? process.execArgv), "--require", path.join(__dirname, "worker-children.js")];
}
// 终止线程里起的、还活着的子进程:POSIX 上 SIGKILL 这个进程(它不是进程组长,它再起的孙进程不在逆之内),Windows 上
// taskkill /T 按父子关系终止进程树。进程已经不在即什么也不做
function killChild(pid) {
  if (process.platform === "win32") {
    try { childProcess.execFileSync("taskkill", ["/pid", String(pid), "/T", "/F"], { stdio: "ignore", windowsHide: true }); }
    catch (_) { /* 已经不在 */ }
    return;
  }
  try { process.kill(pid, "SIGKILL"); } catch (e) { if (e.code !== "ESRCH") throw e; }
}
function workerOwned(p, opts = {}) {
  if (typeof p !== "string" || p === "") throw new Error(`worker: bad script ${JSON.stringify(p)}`);
  if (opts === null || typeof opts !== "object") throw new Error("worker: options must be a record");
  for (const k of Object.keys(opts))
    if (k !== "data" && k !== "limits" && k !== "crash") throw new Error(`worker: unknown option ${k}`);
  let resourceLimits;
  if (opts.limits !== undefined) {
    const l = opts.limits;
    if (l === null || typeof l !== "object") throw new Error("worker: limits must be a record");
    for (const [k, v] of Object.entries(l)) {
      if (!LIMITS.includes(k)) throw new Error(`worker: limits has no field ${k} (has: ${LIMITS.join(", ")})`);
      if (typeof v !== "number" || !Number.isFinite(v) || v <= 0) throw new Error(`worker: limit ${k} must be a positive number`);
    }
    resourceLimits = { ...l };
  }
  const file = path.resolve(root, p);
  if (!fsMod.existsSync(file) || !fsMod.statSync(file).isFile()) throw new Error(`worker: no script ${p}`);
  const crash = takeCrash("worker", opts);
  const chName = `edsl.children.${process.pid}.${workerSeq++}`;
  const children = new Set();
  const ch = new BroadcastChannel(chName);
  ch.unref();
  const st = { w: null, live: true, children, ch, listeners: { message: [], error: [], exit: [] } };
  ch.onmessage = (ev) => {
    const pid = ev.data;
    if (pid < 0) { children.delete(-pid); return; }
    if (st.live) children.add(pid); else killChild(pid); // 释放之后才报到的:当场终止
  };
  workerThreads.setEnvironmentData("edsl.children", chName);
  let w;
  try {
    w = new workerThreads.Worker(file, { workerData: opts.data, resourceLimits, execArgv: workerExecArgv() });
  } catch (e) { ch.close(); throw e; } finally { workerThreads.setEnvironmentData("edsl.children", undefined); }
  st.w = w;
  const exited = new Promise((resolve) => w.on("exit", (code) => {
    const live = st.live;
    if (live) for (const f of st.listeners.exit) f(code);
    resolve(code);
    if (live && crash) crash(`exited (${code})`);
    // 线程退出前报出的 pid 可能还在路上:再等一轮事件循环才关频道
    setImmediate(() => { if (!st.live) for (const pid of children) killChild(pid); ch.close(); });
  }));
  w.on("message", (m) => { if (st.live) for (const f of st.listeners.message) f(m); });
  w.on("error", (e) => { if (st.live) for (const f of st.listeners.error) f(String(e?.message ?? e)); });
  const pub = Object.freeze({
    exited,
    postMessage(v) { if (!st.live) throw new Error("worker: worker released"); w.postMessage(v); },
    on(event, f) {
      if (!(event in st.listeners)) throw new Error(`worker: unknown event ${event}`);
      if (typeof f !== "function") throw new Error("worker: listener is not a function");
      st.listeners[event].push(f);
    },
  });
  workers.set(pub, st);
  return pub;
}
function stopWorker(pub) {
  const st = workers.get(pub);
  if (!st || !st.live) return;
  st.live = false;
  st.w.terminate().catch(() => {});
  const errs = [];
  for (const pid of st.children) { try { killChild(pid); } catch (e) { errs.push(`${pid}: ${e.message}`); } }
  st.children.clear();
  if (errs.length) throw new Error(`worker: cannot kill child process(es) ${errs.join("; ")}`);
}

// 调用期作用域:(c <- resource calls)。载荷闭包在调用期(工具执行、路由处理器)发起的工作,原先不归任何人:
// 插件卸载后子进程照跑、计时器照响、请求照发(EDSL.md 5.2 末尾)。现在程序获取一个作用域,把句柄交给载荷,
// 载荷在调用期经它获取:
//
//   c.<原语>(参数 …)             原语表里 scope 不为 false 的每个原语一个同名方法,参数同原语(process、timeout、interval、
//                                listen、tcp、connect、watch、worker),由表生成(edsl/PRINCIPLES.md P5)。异步获取的兑现获取到的
//                                东西;资源自己结束(进程、线程退出,连接最终关闭,单次计时器到时)即移出。作用域里不收 crash
//   c.run(cmd, args, opts)       短命子进程:关掉 stdin,收集输出,兑现 { code, signal, stdout, stderr }
//   c.release(x)                 提前释放上面任一项获取的东西
//   c.within(async (k) => ...)   开一个子作用域,函数兑现或拒绝时关闭:一次调用里获取的东西随调用结束释放
//   c.signal                     作用域关闭时中止的 AbortSignal,交给 fetch 之类
//   c.active                     作用域里还持有的项数(诊断与测试用)
//
// 逆:关闭作用域 = 中止 signal,再把仍持有的项按获取的逆序各自释放,用的是上面已经审过的原语的逆;
// 子作用域是父作用域里的一项,随父关闭。关闭之后再获取即抛错。所以新的东西只有"作用域"这一层簿记,
// 不新增外部世界的逆。
//
// 次序:闭包要用句柄,把闭包贡献出去的 put 必然在 resource calls 之后入栈、先撤销。于是卸载时先作废闭包
// (不再有新调用),再关作用域(在途调用获取的东西全部释放)。两步之间在途调用还能获取,关闭时一并释放。
// 某一项释放失败时其余照常释放,关闭最后抛出汇总的错误,由撤销栈记为泄漏(errors/Resource.v)。
const scopes = new WeakMap(); // 交给载荷的对象 -> 内部状态
function openScope() {
  const st = { entries: new Set(), ctl: new AbortController(), closed: false };
  const live = () => { if (st.closed) throw new Error("calls: scope closed"); };
  const drops = new WeakMap(); // 获取的东西 -> 释放它并移出作用域
  // 登记一项;返回的 drop 幂等:已经移出(释放过或作用域已关)时什么也不做
  const add = (release) => {
    const e = { release };
    st.entries.add(e);
    return () => { if (st.entries.delete(e)) e.release(); };
  };
  const later = (pr, pending) => {
    return pending.then((x) => {
      if (st.closed) { pr.release(x); throw new Error("calls: scope closed"); }
      const drop = add(() => pr.release(x));
      drops.set(x, drop);
      if (pr.scope.end) pr.scope.end(x)?.then?.(drop);
      return x;
    });
  };
  // 同步获取: 登记一项; 资源自己结束 (end) 即移出
  const now = (d, args) => {
    live();
    let drop = null;
    const h = d.acquire(...(d.scope.wrap ? d.scope.wrap(args, () => drop()) : args));
    drop = add(() => d.release(h));
    if (d.scope.end) d.scope.end(h)?.then?.(drop);
    const out = d.scope.token ? Object.freeze(Object.create(null)) : h;
    drops.set(out, drop);
    return out;
  };
  // 原语表里进作用域的每个原语一个同名方法 (edsl/PRINCIPLES.md P5)
  const generated = Object.fromEntries(Object.entries(prims).filter(([, d]) => d.scope).map(([name, d]) =>
    [name, d.scope.async ? (...args) => { live(); return later(d, d.acquire(...args)); } : (...args) => now(d, args)]));
  const api = {
    signal: st.ctl.signal,
    get active() { return st.entries.size; },
    ...generated,
    run(cmd, args, opts) {
      const p = api.process(cmd, args, opts);
      let stdout = "", stderr = "";
      p.stdin.end();
      p.stdout.setEncoding("utf8");
      p.stderr.setEncoding("utf8");
      const ended = (s, onData) => new Promise((r) => { s.on("data", onData); s.on("end", r); s.on("close", r); });
      return Promise.all([p.exited, ended(p.stdout, (d) => (stdout += d)), ended(p.stderr, (d) => (stderr += d))])
        .then(([{ code, signal }]) => Object.freeze({ code, signal, stdout, stderr }));
    },
    release(x) {
      const drop = drops.get(x);
      if (!drop) throw new Error("calls: not acquired in this scope");
      drop();
    },
    async within(fn) {
      live();
      const k = openScope();
      const drop = add(() => closeScope(k));
      try { return await fn(k); } finally { drop(); }
    },
  };
  Object.freeze(api);
  scopes.set(api, st);
  return api;
}
function closeScope(api) {
  const st = scopes.get(api);
  if (!st || st.closed) return;
  st.closed = true;
  st.ctl.abort(new Error("calls: scope closed"));
  const es = [...st.entries].reverse();
  st.entries.clear();
  const errs = [];
  for (const e of es) { try { e.release(); } catch (err) { errs.push(String(err?.message ?? err)); } }
  if (errs.length) throw new Error(`calls: ${errs.length} release(s) failed: ${errs.join("; ")}`);
}

// 长寿子进程:(p <- resource process cmd args [opts])。获取即启动 cmd args,释放即终止它的整棵进程树,
// 同一个所有者(撤销栈上的这一项)负责启动与终止,与审计里"由外壳或模块级对象持有"(PRIMITIVES.md 第 1 节)
// 相对。opts 只有 cwd 与 env(env 叠在宿主的环境之上,只进子进程,不写 process.env)。
//
// 载荷经句柄拿到的是 { pid, stdin, stdout, stderr, exited }:三个管道与一个在进程退出时兑现的
// { code, signal }。拿不到 ChildProcess 本身,所以载荷 kill 不了、unref 不了它,也不会让它脱离所有者。
// 管道在载荷取用之前不流动;子进程写满管道缓冲区就会阻塞,这是 Node 管道的常态。
//
// 逆:
//   - 获取失败(命令不存在、没有权限)时 Node 同步给出 pid === undefined,acquire 即抛错,撤销栈照常
//     释放已获取的前缀;
//   - POSIX:子进程以 detached 启动,自成进程组,release 向整组发 SIGKILL。组长先退出、孙进程还在时组仍在,
//     照样杀掉;组已空(ESRCH)即已经没有要终止的。主动 setsid 脱离进程组的孙进程不在逆之内;
//   - Windows:没有进程组,release 用 `taskkill /T /F` 按父子关系终止进程树;子进程已经退出时什么也不做
//     (父子关系已断,pid 也可能被重用)。父进程先死的孙进程不在逆之内。Node 在收尸之前一直持有进程句柄,
//     pid 不会在 taskkill 之前被重用;
//   - 强制终止,没有"先请求退出、超时再杀"的体面关闭:那要异步的 release,演算里释放是一个原子步。
//     要体面关闭,由载荷在调用期自己关(例如向 stdin 写退出命令);release 是兜底。
//   - 子进程自己退出时撤销栈上的这一项照旧留着(与 timeout 到时相同),release 在 POSIX 上只清理组里的
//     残余。默认退出不触发重载,载荷经 exited 得知;opts.crash #t 时自己退出即所在 fiber 外部失败(见 withCrash,
//     edsl/PROTOTYPE.md 10.56),"后端挂了"就由生命周期处理:fiber 卸载、依赖它的跟着卸载,换了视图或 restart 再来。
//     opts 于是是 cwd、env 与 crash。
const childProcess = require("child_process");
const owned = new WeakMap(); // 交给载荷的对象 -> { child, exited }
function spawnOwned(cmd, args = [], opts = {}) {
  if (typeof cmd !== "string" || cmd === "") throw new Error(`process: bad command ${JSON.stringify(cmd)}`);
  if (!Array.isArray(args) || !args.every((a) => typeof a === "string"))
    throw new Error("process: arguments must be a list of strings");
  if (opts === null || typeof opts !== "object") throw new Error("process: options must be a record");
  for (const k of Object.keys(opts))
    if (k !== "cwd" && k !== "env" && k !== "crash") throw new Error(`process: unknown option ${k}`);
  if (opts.cwd !== undefined && typeof opts.cwd !== "string") throw new Error("process: cwd must be a string");
  const env = opts.env ?? {};
  if (env === null || typeof env !== "object" || !Object.values(env).every((v) => typeof v === "string"))
    throw new Error("process: env must be a record of strings");
  const crash = takeCrash("process", opts);
  const child = childProcess.spawn(cmd, [...args], {
    cwd: opts.cwd, env: { ...process.env, ...env }, stdio: "pipe",
    detached: process.platform !== "win32", windowsHide: true,
  });
  const st = { child, exited: false };
  const exited = new Promise((resolve) => {
    child.on("exit", (code, signal) => {
      st.exited = true;
      resolve(Object.freeze({ code, signal }));
      if (crash && !st.done) crash(`exited (${signal ?? code})`);
    });
  });
  child.on("error", () => {}); // 启动失败由下面同步报告;之后的错误(如 kill 失败)由 release 报告
  if (child.pid === undefined) throw new Error(`process: cannot start ${cmd}`);
  const pub = Object.freeze({ pid: child.pid, stdin: child.stdin, stdout: child.stdout, stderr: child.stderr, exited });
  owned.set(pub, st);
  return pub;
}
function killOwned(pub) {
  const st = owned.get(pub);
  if (!st || st.done) return;
  st.done = true;
  const pid = st.child.pid;
  if (process.platform === "win32") {
    if (st.exited) return;
    try {
      childProcess.execFileSync("taskkill", ["/pid", String(pid), "/T", "/F"], { stdio: "ignore", windowsHide: true });
    } catch (e) {
      if (e.status !== 128) throw new Error(`process: taskkill ${pid} failed (${e.status ?? e.code})`); // 128:进程已不在
    }
    return;
  }
  try { process.kill(-pid, "SIGKILL"); } catch (e) { if (e.code !== "ESRCH") throw e; }
}
function prim(name) {
  if (!Object.hasOwn(prims, name)) throw new Error(`unknown primitive ${name}`); // 名字与参数个数由前端检查
  return prims[name];
}

// ---------------------------------------------------------------- 工具
// ---------------------------------------------------------------- 持久数据(edsl/PERSIST.md 3.1)
// 声明是 { fields: [[名字, 类型, 默认值], ...] } 或 "inherit";类型是 int、string、bool、list string、list int
function dataFields(plugin) {
  const d = plugin && plugin.data;
  return d && typeof d === "object" && Array.isArray(d.fields) ? d.fields : null;
}
function dataTypeOk(ty, v) {
  switch (ty) {
    case "int": return Number.isInteger(v);
    case "string": return typeof v === "string";
    case "bool": return typeof v === "boolean";
    case "list string": return Array.isArray(v) && v.every((x) => typeof x === "string");
    case "list int": return Array.isArray(v) && v.every(Number.isInteger);
    default: return false;
  }
}
// 校验(R2 的 ok):恰好是声明的字段,类型相符
function dataValid(fields, d) {
  if (d === null || typeof d !== "object" || Array.isArray(d)) return false;
  const names = fields.map((f) => f[0]);
  if (Object.keys(d).some((k) => !names.includes(k))) return false;
  return fields.every(([n, ty]) => Object.hasOwn(d, n) && dataTypeOk(ty, d[n]));
}
function dataDefaults(fields) { return Object.fromEntries(fields.map(([n, , v]) => [n, Array.isArray(v) ? [...v] : v])); }
// 按声明的字段序规范化,比较用
function dataKey(fields, d) { return JSON.stringify(fields.map(([n]) => d[n])); }
// 自动迁移 τ(PERSIST.md 4.3):同名同类型的字段带过去,其余取新默认值;lost 收下类型变了而丢掉旧值的字段
function dataMigrate(oldFields, old, newFields, lost = []) {
  const out = dataDefaults(newFields);
  for (const [n, ty] of newFields) {
    const o = oldFields && oldFields.find((f) => f[0] === n);
    if (!o || !old) continue;
    if (o[1] === ty) out[n] = old[n]; else lost.push(n);
  }
  return out;
}

// 存着的数据不合当前声明时 (插件换了版本而存储没跟着迁移, 比如 Cordis 的 loader 换了插件、配置原样留着): 同名且类型
// 相符的字段留下, 其余取默认值 (自动迁移 τ, 旧类型按值认)
function dataRecover(fields, stored) {
  const out = dataDefaults(fields);
  if (stored === null || typeof stored !== "object" || Array.isArray(stored)) return out;
  for (const [n, ty] of fields) if (Object.hasOwn(stored, n) && dataTypeOk(ty, stored[n])) out[n] = stored[n];
  return out;
}

function freeze(x) {
  if (x && typeof x === "object" && !Object.isFrozen(x)) {
    Object.freeze(x);
    for (const v of Object.values(x)) freeze(v);
  }
  return x;
}
// 把值里的函数换成可撤销的包装。撤销对应的 put/provide 时作废,之后再调用就抛错,
// 所以宿主缓存的闭包在插件卸载后也调不到。已经包过的函数再包一层:任一层作废即作废。
function seal(x, cell) {
  if (x !== null && typeof x === "object" && handles.has(x)) return x; // 资源句柄原样保留(可经 F 交给子 fiber)
  if (typeof x === "function") {
    const f = x;
    return function (...a) {
      if (cell.revoked) throw new Error(`revoked: ${cell.who}`);
      return f.apply(this, a);
    };
  }
  if (x && typeof x === "object") {
    const y = Array.isArray(x) ? [] : {};
    for (const [k, v] of Object.entries(x)) y[k] = seal(v, cell);
    return freeze(y);
  }
  return x;
}
// ---------------------------------------------------------------- 贡献键
// docs/extensions/CONTRIB.md 与 theories/Services/Contrib.v、ContribOrder.v、Ext/Hygiene.v(edsl/PROTOTYPE.md 10.19)。
// 一份贡献是 (标记, 名字, 值):
//   - 标记由运行时填,是贡献者 fiber 的作用域(键卫生的规范路径,不随调度变化,同一组件的两个实例也不同),
//     插件伪造不了(H3):值里不许有 tag 字段;
//   - 名字写在值里:name(字符串),public(布尔,默认 false,即私有),prio(非负整数,默认 0)。公开与否是名字的
//     一部分,私有的 "ls" 与公开的 "ls" 是两个名字,所以 public 真是名字的函数(Contrib.v 的 public : Name -> bool);
//     没有 name 的贡献只进多重集与链,不参与表的解析。
//   - 守卫写在值里:when(可选),是同一个键上名字是否出现的纯谓词(theories/Services/ContribGuard.v,edsl/PROTOTYPE.md 10.33):
//       g ::= true | "名字"(即 { has: "名字" },公开名)| { has: 名字, public?: 布尔,默认 true }
//           | { not: g } | { all: [g...] } | { any: [g...] }
//     has x 对贡献者的标记求值:x 公开时看全部生效的贡献,私有时只看本标记的。
// 推导是 resolve ∘ effective:先求生效的贡献(effective),再在它们上面解析、排链。effective 也只取决于多重集:
//   - 节点是 (名字, 私有名时的标记);一份贡献的节点依赖它守卫里的各个原子,原子在奇数个 not 之下是负的;
//   - 秩按多重集现算(分层):秩 r(n) 是 n 处各贡献的各原子 r(m) + (负 ? 1 : 0) 的最大值,封顶 N(节点数加一),从 0 迭代
//     到不动点;到顶的节点是坏的(在经过负边的环上,或依赖这样的环),它的贡献都不生效,读它得 unstratified(值,
//     不是失败,与 conflict 同类);
//   - 好的节点按秩从低到高逐层求最小不动点:同一层里只有正依赖,单调;负依赖只指向更低的层,已经定了。
//   只有正条件时没有坏节点,结果是最小不动点,且对多重集单调(多一份贡献不会让别的贡献失效)。
// 推导(都只取决于传入贡献的多重集,与贡献的先后无关;Manager 传入的是对外可见的贡献,见 published):
//   - resolve(读者标记 q, 名字):私有名只看标记为 q 的贡献,公开名看全部;取优先级最高的那些条目,去重后没有即
//     absent,恰好一个即 one,否则 conflict(冲突是值,不让任何 fiber 失败),冲突各方按全序排好(parties);
//   - chain(名字):这个名字下的全部贡献按全序排好:优先级高者在前,同优先级按标记、再按值的规范序列化决胜
//     (ContribOrder.prio_order;值里的函数序列化成同一个占位,所以只差函数体的两份贡献次序不定,见 10.19)。
// 启动程序读不到贡献(语言里的 read 只读冻结部分 F),所以 contrib_meet 的覆盖条件按构造成立(covers_no_read)。
function checkContribution(v) {
  if (v === null || typeof v !== "object" || Array.isArray(v)) return;
  if (Object.hasOwn(v, "tag")) throw new Error("a contribution cannot carry a tag (the runtime fills it in)");
  if (Object.hasOwn(v, "name") && typeof v.name !== "string") throw new Error("contribution name must be a string");
  if (Object.hasOwn(v, "public") && typeof v.public !== "boolean") throw new Error("contribution public must be a boolean");
  if (Object.hasOwn(v, "prio") && !(Number.isInteger(v.prio) && v.prio >= 0))
    throw new Error("contribution prio must be a non-negative integer");
  if (Object.hasOwn(v, "when")) guardOf(v.when);
}
// 守卫的规范形:{ k: "true" } | { k: "has", name, public } | { k: "not", g } | { k: "and"|"or", gs }
function guardOf(g) {
  const bad = () => { throw new Error(`contribution guard must be true, a name, {has}, {not}, {all} or {any}: ${JSON.stringify(g)}`); };
  if (g === undefined || g === true) return { k: "true" };
  if (typeof g === "string") return { k: "has", name: g, public: true };
  if (g === null || typeof g !== "object" || Array.isArray(g)) bad();
  const ks = Object.keys(g);
  if (Object.hasOwn(g, "has")) {
    if (typeof g.has !== "string" || ks.some((k) => k !== "has" && k !== "public")) bad();
    if (Object.hasOwn(g, "public") && typeof g.public !== "boolean") bad();
    return { k: "has", name: g.has, public: g.public !== false };
  }
  if (ks.length !== 1) bad();
  if (ks[0] === "not") return { k: "not", g: guardOf(g.not) };
  if ((ks[0] === "all" || ks[0] === "any") && Array.isArray(g[ks[0]]))
    return { k: ks[0] === "all" ? "and" : "or", gs: g[ks[0]].map(guardOf) };
  return bad();
}
const nodeOf = (tag, name, pub) => (pub ? `+${name}` : `-${tag}\u0000${name}`);
function atomsOf(g, tag, pos = true, out = []) {
  if (g.k === "has") out.push({ node: nodeOf(tag, g.name, g.public), pos });
  else if (g.k === "not") atomsOf(g.g, tag, !pos, out);
  else if (g.k === "and" || g.k === "or") for (const h of g.gs) atomsOf(h, tag, pos, out);
  return out;
}
function holds(E, tag, g) {
  switch (g.k) {
    case "true": return true;
    case "has": return E.some((e) => e.name === g.name && e.public === g.public && (g.public || e.tag === tag));
    case "not": return !holds(E, tag, g.g);
    case "and": return g.gs.every((h) => holds(E, tag, h));
    default: return g.gs.some((h) => holds(E, tag, h));
  }
}
// 生效的贡献与坏节点(见上)。没有守卫时就是全部。
function effective(es) {
  if (es.every((e) => e.guard.k === "true")) return { eff: es, bad: new Set() };
  for (const e of es) { e.node = nodeOf(e.tag, e.name, e.public); e.atoms = atomsOf(e.guard, e.tag); }
  const ns = new Set(es.flatMap((e) => [e.node, ...e.atoms.map((a) => a.node)]));
  const N = ns.size + 1; // 同 ContribGuard.v: 封顶是节点数加一, 好节点的秩至多是节点数
  let r = new Map();
  for (let changed = true; changed;) {
    const r2 = new Map();
    for (const e of es) {
      let m = r2.get(e.node) ?? 0;
      for (const a of e.atoms) m = Math.max(m, (r.get(a.node) ?? 0) + (a.pos ? 0 : 1));
      r2.set(e.node, Math.min(N, m));
    }
    changed = [...r2].some(([n, v]) => (r.get(n) ?? 0) !== v);
    r = r2;
  }
  const rank = (n) => r.get(n) ?? 0;
  const bad = new Set([...ns].filter((n) => rank(n) === N));
  const on = new Set();
  for (let k = 0; k < N; k++) {
    for (let grew = true; grew;) {
      grew = false;
      const E = es.filter((e) => on.has(e));
      for (const e of es)
        if (!on.has(e) && !bad.has(e.node) && rank(e.node) === k && holds(E, e.tag, e.guard)) { on.add(e); grew = true; }
    }
  }
  return { eff: es.filter((e) => on.has(e)), bad };
}
// 值的规范序列化:键排序,函数一律 "<fn>"
function canon(x) {
  if (typeof x === "function") return '"<fn>"';
  if (x === null || typeof x !== "object") return JSON.stringify(x) ?? "null";
  if (Array.isArray(x)) return `[${x.map(canon).join(",")}]`;
  return `{${Object.keys(x).sort().map((k) => `${JSON.stringify(k)}:${canon(x[k])}`).join(",")}}`;
}
// 存活贡献 { tag, value } -> 条目
function entryOf(c) {
  const v = c.value;
  const rec = v !== null && typeof v === "object" && !Array.isArray(v) ? v : {};
  return { tag: c.tag, name: typeof rec.name === "string" ? rec.name : null, public: rec.public === true,
           prio: Number.isInteger(rec.prio) ? rec.prio : 0, value: v, vkey: canon(v), guard: guardOf(rec.when) };
}
// 全序:优先级高者在前,再按标记、值的规范序列化
const ecmp = (a, b) => b.prio - a.prio || (a.tag < b.tag ? -1 : a.tag > b.tag ? 1 : 0)
  || (a.vkey < b.vkey ? -1 : a.vkey > b.vkey ? 1 : 0);
function topEntries(es) {
  if (es.length === 0) return [];
  const m = Math.max(...es.map((e) => e.prio));
  const seen = new Set();
  return es.filter((e) => e.prio === m).filter((e) => {
    const k = `${e.tag}\u0000${e.vkey}`;
    if (seen.has(k)) return false;
    seen.add(k);
    return true;
  });
}
function resolveContrib(cs, q, name, pub) {
  const all = cs.map(entryOf);
  const { eff, bad } = effective(all);
  if (bad.has(nodeOf(q, name, pub)))
    return { kind: "unstratified", parties: all.filter((e) => e.name === name && e.public === pub && (pub || e.tag === q))
      .sort(ecmp).map((e) => ({ tag: e.tag, value: e.value })) };
  const es = eff.filter((e) => e.name === name && e.public === pub && (pub || e.tag === q));
  const top = topEntries(es);
  if (top.length === 0) return { kind: "absent" };
  if (top.length === 1) return { kind: "one", tag: top[0].tag, value: top[0].value };
  return { kind: "conflict", parties: top.sort(ecmp).map((e) => ({ tag: e.tag, value: e.value })) };
}
function chainContrib(cs, name, pub) {
  return effective(cs.map(entryOf)).eff.filter((e) => e.name === name && e.public === pub).sort(ecmp)
    .map((e) => ({ tag: e.tag, value: e.value }));
}

const sameView =(a, b) => {
  if (a === null || b === null) return a === b;
  const ka = Object.keys(a), kb = Object.keys(b);
  return ka.length === kb.length && ka.every((k) => a[k] === b[k]);
};
// freer 形式的程序(edsl/FREER.md 第 21 节):节点是 { op: 指令, next: (输出) => 节点 } 或 { done: true }。
// 与生成器不同,节点是值:同一个节点可以再走一次,所以回卷之后能从撤销栈里记下的节点继续(theories/Ext/Rewind.v 的 es_done)。
// freerGen 把它包成 _run 用的生成器接口;at 是交出了指令、还在等输出的那个节点(started 时)。
// ctl(指令) 处理选择点的两条控制指令(I.try、I.endTry),它们不交给 _run
function freerGen(node, started = false, ctl = null) {
  let cur = node;
  return {
    next(v) {
      if (started) cur = cur.next(v);
      started = true;
      while (!cur.done && (cur.op.op === "try" || cur.op.op === "endTry")) {
        if (ctl) ctl(cur.op);
        cur = cur.next(undefined);
      }
      return cur.done ? { done: true } : { done: false, value: cur.op };
    },
    at() { return cur; },
    return() {},
  };
}
// 交错的分支里不能开选择点(撤到它的栈深会连别的分支的项一起撤):程序失败
const noTryInPar = () => { throw new Error("try inside a par branch"); };
// 依次走各分支,再接 k():par 不交错时的顺序程序(也是交错的一种)
function chainFreer(branches, k) {
  const go = (i, node) => {
    if (node === undefined) return i < branches.length ? go(i + 1, branches[i]) : k(undefined);
    if (node.done) return go(i, undefined);
    return { op: node.op, next: (v) => go(i, node.next(v)) };
  };
  return go(0, undefined);
}
// 可选键在视图里记作 "?k"(target):去掉 k 也去掉它
const dropView = (w, ks) => { const r = {}; for (const k of Object.keys(w)) if (!ks.includes(k) && !(k[0] === "?" && ks.includes(k.slice(1)))) r[k] = w[k]; return r; };
// freer 插件的读入栈 (见 _run); 比较的是插件写的名字
// 回卷留下的项: 不碰 ks 的 put 与读, 以及不碰任何键的资源与 on 登记 (edsl/FREER.md 32 节; Ext/RewindKeyFree.v: 资源是世界键上的操作,
// on 登记不是项, 这仍是 Ext/Rewind.v 的 Kept):
// 它们的参数与处理器只用到更早的、同样留下的项读到的值。spawn 项 (含反应子 fiber 与 each 成员) 不留, 回卷经 _undo 先处置子 fiber、等它移除再撤。
// 层目标上的 put (kind "layer", 键在 info.key) 也是 put, 不碰 ks 就留下 (test/freer-diff.mjs 在 fork 线上对出的)
const KEYFREE = new Set(["resource", "on"]);
const keyOf = (u) => (u.kind === "layer" ? u.info.key : u.name);
const keptBy = (ks, acc) => acc.every((u) => KEYFREE.has(u.kind) || ((u.kind === "put" || u.kind === "read" || u.kind === "layer") && !ks.includes(keyOf(u)))) && !acc[0]?.par;
function mulberry32(seed) {
  return function () {
    seed |= 0; seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// ---------------------------------------------------------------- 管理器
//
// 键卫生(keys/,edsl/PROTOTYPE.md 10.18):默认的 keys: "scoped" 照 keys/theories/Scoped.v 实现。
//   - 运行时的键带作用域:fiber 提供名字 x 写的是键 `${scope}::${x}`,所以绑定永远不冲突(K1、K3)。作用域是
//     规范路径:根是安装时给的实例 id(默认插件名),同一实例在旧 fiber 移除之前再装即拒绝;第 j 次 spawn 的
//     子 fiber 是 `${scope}/${j}`(j 按本次加载计数);反应子 fiber 是 `${scope}/on:${事件}#${名字}`。
//   - 插件声明 provide(全部提供的名字)与 exports(导出的名字 -> 优先级),其余是私有的(K2);依赖分 inject
//     (导出名,Global)、local(私有名,Local)与 optional(可选的导出名)。没有 exports 字段的手写程序对象按
//     "全部导出、优先级 0"读(K6 的保守读法)。
//   - Local x:沿父链找最近的、私有地提供 x 的祖先,解析为它的键。
//   - Global x:根 fiber 在导出名空间里选——候选是导出 x 且键可见(已绑定、提供者 Active)的 fiber,优先级唯一
//     最高者胜出;没有或并列都未解析(target 为 ⊥),并列作为诊断报告(K4,conflicts())。子 fiber 不选,继承
//     父 fiber 当前视图里的选择(Scoped.inherit;父插件要声明子插件的导出依赖,即 kSub,由链接期检查)。带作用域
//     的反应依赖的作用域实例键例外,由子 fiber 自己选(Intersect 与键卫生的组合还没有形式化)。
//   - 选择变了(更好的候选 Active、出现并列)target 就变,fiber 经 divert / leave 重新加载,即 X-Divert / X-Leave。
//   - 可选依赖按导出名解析,没有唯一候选时读作缺席(Optional 与键卫生的组合同样还没有形式化)。
// keys: "core" 是原来的核心语义(键是全局名字,插入、spawn、provide 时检查冲突),只给与核心演算的逐步对拍用
// (difftest/rt/)。两者在核心报冲突处分开(keys/theories/ScopedCons.v 的三处)。
class Manager {
  // world(组件名, 请求) -> 回答 | undefined(拒绝) | promise;抛错也是拒绝。见 ask。world.subscribe(组件名, 请求, notify) 可选:
  // observe 的请求第一次问时调用它订阅,回答可能变了时世界调 notify(),交回取消订阅的函数(见 _watch)。
  // schedule(edsl/EDSL.md 16):"patient" 只在没有别的生命周期步可走、也没有 fiber 在加载或卸载时才开始加载
  // (theories/ReachPatient.v 的 Patient),于是一批输入之后每个 fiber 至多开始一次(reach_L4_patient,含 spawn),
  // 开始与转为 Active 时上游都是当前的(GlitchFresh 的 fresh_begin_patient、fresh_done_patient);"eager" 是原来的
  // 调度,哪个 fiber 能走就走,与 Cordis 一样既不耐心也不按秩,只留作对照。
  constructor({ keys = "scoped", world = null, schedule = "patient", voidOnLeave = true, providersFirst = true, threads = null } = {}) {
    // par 的分支挑法:null 时轮流;数字是种子,随机挑(对拍用)
    this.pickThread = threads === null ? null : mulberry32(threads);
    this.world = world; // 经 set world 包上来源(withSources)
    this.providersFirst = providersFirst; // 耐心调度下等导出者 (settle,keys/theories/KeysPatient.v 的 KPatient,edsl/EDSL.md 19.2);关掉只为对照
    this.fallbacks = 0; // 守卫挡住所有开始、照常开始的次数:这些开始不在 kreach_L4_patient 的保证之内
    // 离开 Active 时作废在途事件(docs/properties/PROPERTIES.md 第 8 节 E6 末,EDSL.md 第 18 节):还没开始的反应子 fiber 立即处置
    // (O-Dispose),不等卸载走到退役它(依赖者还装着时守卫 held 让卸载什么都撤不了)。处置了又不在装着的 fiber
    // 永远不会运行(EventsOrder.retired_never_runs)。voided 记下最近一次离开处置了谁,供对拍补上这些 O-Dispose
    this.voidOnLeave = voidOnLeave;
    this.voided = [];
    if (schedule !== "patient" && schedule !== "eager") throw new Error(`unknown schedule ${schedule}`);
    this.patient = schedule === "patient";
    this.answers = new Map(); // 组件名、\0、请求的规范序列化 -> 回答
    this.observed = []; // observe 的通知引起的重载(组件名),按发生的次序
    if (keys !== "scoped" && keys !== "core") throw new Error(`unknown keys mode ${keys}`);
    this.scoped = keys === "scoped";
    this.next = 0;
    this.fibers = new Map();   // id -> fiber
    this.bindings = new Map(); // 键 -> { pid, owner, F, C: [{token, value}] };scoped 时键是 `${scope}::${name}`
    this.byPid = new Map();    // pid -> 键
    this.log = [];
    // 外部资源的去向(errors/Resource.v):每个获取过的资源要么仍由某个 fiber 持有(在累加器里),
    // 要么已释放,要么释放失败而记为泄漏。泄漏只作诊断,不标在 fiber 上,卸载照常进行。
    this.released = [];
    this.leaked = [];
    // 持久数据(edsl/PERSIST.md 3.4):根的实例名 -> 数据。没有的取默认值(冷启动)。writes 记下每次生效的写入与升级,
    // 它们在演算里是输入(UUpd),不是程序的步,对拍时补上
    this.data = new Map();
    this.writes = [];
  }
  fresh() { return this.next++; }
  _root(f) { while (f && f.parent !== null) f = this.fibers.get(f.parent); return f; }
  dataOf(id) {
    const r = this._root(this.fibers.get(id));
    const fs = r && dataFields(r.plugin);
    if (!fs) return null;
    return this.data.has(r.scope) ? this.data.get(r.scope) : dataDefaults(fs);
  }
  // 宿主一侧的写(与 I.updateData 同一条路):返回 "rejected" | "same" | "restart" | "stored"
  writeData(id, patch) {
    const r = this._root(this.fibers.get(id));
    const fs = r && dataFields(r.plugin);
    if (!fs) return "rejected";
    const cur = this.dataOf(r.id);
    const next = { ...cur, ...patch };
    if (!dataValid(fs, next)) return "rejected";
    if (dataKey(fs, next) === dataKey(fs, cur)) return "same";
    this.data.set(r.scope, freeze(next));
    this.writes.push({ instance: r.scope, data: next });
    return this.restart(r.id) ? "restart" : "stored";
  }
  // 升级(R2,PERSIST.md 3.4):根换成 plugin 的新版本。数据按自动迁移 τ 带过去并校验,通不过就不动(退回);
  // 通过则重启根,卸载完成之后(回到 Inactive 的那一步)换上新版本与迁移后的数据,再照常加载
  upgrade(id, plugin) {
    const f = this.fibers.get(id);
    if (!f || f.parent !== null || f.disposed) return { ok: false, why: "not a live root" };
    const nf = dataFields(plugin), lost = [];
    let d = null;
    if (nf) {
      d = dataMigrate(dataFields(f.plugin), this.dataOf(id), nf, lost);
      if (!dataValid(nf, d)) return { ok: false, why: "migrated data is invalid" };
    }
    f.upgradeTo = { plugin, data: d };
    this.writes.push({ instance: f.scope, upgrade: plugin.name, data: d });
    if (f.phase === "loading" || f.phase === "active") this.restart(id);
    return { ok: true, lost };
  }

  // O-Insert(scoped 时是 X-Insert:根的作用域是实例 id,已被在场的 fiber 占用即拒绝)
  install(plugin, { instance = plugin.name } = {}) {
    if (this.scoped) {
      for (const f of this.fibers.values())
        if (f.parent === null && f.scope === instance) throw new Error(`instance ${instance} is taken`);
    } else {
      for (const f of this.fibers.values())
        for (const k of plugin.provide)
          if (f.plugin.provide.includes(k))
            throw new Error(`${plugin.name} 与 ${f.plugin.name} 都提供 ${k}`);
    }
    return this._add(plugin, null, String(instance));
  }
  _add(plugin, parent, scope) {
    const id = this.fresh();
    this.fibers.set(id, {
      id, plugin, parent, scope, spawns: 0, phase: "inactive", gen: null, last: undefined,
      acc: [], view: null, fview: null, error: null, disposed: false, pending: null, restartAfter: false, lseq: null,
    });
    return id;
  }

  // ---- 键卫生
  exportsOf(plugin) { return plugin.exports ?? Object.fromEntries(plugin.provide.map((k) => [k, 0])); }
  isPrivate(plugin, name) { return plugin.provide.includes(name) && !Object.hasOwn(this.exportsOf(plugin), name); }
  ownKey(f, name) { return this.scoped ? `${f.scope}::${name}` : name; }
  // 导出名 name 的解析:候选是导出它且键可见的 fiber,优先级唯一最高者胜出(Scoped.select)
  select(name) {
    const cands = [];
    for (const m of this.fibers.values()) {
      const ex = this.exportsOf(m.plugin);
      if (!Object.hasOwn(ex, name)) continue;
      const pid = this.visible(this.ownKey(m, name));
      if (pid !== null) cands.push({ fiber: m.id, prio: ex[name], pid });
    }
    if (cands.length === 0) return { pid: null, tie: false, cands };
    const top = Math.max(...cands.map((c) => c.prio));
    const best = cands.filter((c) => c.prio === top);
    return best.length === 1 ? { pid: best[0].pid, tie: false, cands } : { pid: null, tie: true, cands };
  }
  // 诊断:当前并列的导出名(K4:冲突是值,不让任何 fiber 失败)
  conflicts() {
    const names = new Set();
    for (const m of this.fibers.values()) for (const n of Object.keys(this.exportsOf(m.plugin))) names.add(n);
    return [...names].filter((n) => this.select(n).tie).sort();
  }
  resolveGlobal(f, name) {
    if (!this.scoped) return this.visible(name);
    const sc = f.plugin.scope;
    // 挂进实例上下文的子 fiber (I.mount) 是那个上下文的插件, 不继承父 fiber 的选择, 像根 fiber 一样自己选
    if (f.parent === null || f.mounted || (sc && sc.key === name)) return this.select(name).pid;
    // 子 fiber 继承父 fiber 的选择(Scoped.inherit);父插件没有声明这个导出依赖时解析不了。继承来的选择还要是
    // 新鲜的(Scoped.fresh):等于现在选会选出的那个。更好的候选出现、出现并列之后它就过时了,target 为 ⊥,子 fiber
    // 不再开始、不再走,而是转去卸载(X-Divert / X-Leave),父 fiber 也一样过时,带着子树重来。
    // (起初只查继承来的键仍可见,子 fiber 在选择过时之后照走;与 Scoped.v 的逐步对拍查出了这一处。)
    const p = this.fibers.get(f.parent);
    if (!p || !p.view) return null;
    const pid = Object.hasOwn(p.view, name) ? p.view[name] : p.view["?" + name];
    if (pid === null || pid === undefined) return null;
    return this.select(name).pid === pid ? pid : null;
  }
  // 子 fiber 继承来的选择已经过时:父 fiber 的视图里这个名字有解析,而现在选出的不是它
  staleInherited(f, name) {
    if (!this.scoped || f.parent === null || f.mounted) return false;
    const sc = f.plugin.scope;
    if (sc && sc.key === name) return false;
    const p = this.fibers.get(f.parent);
    if (!p || !p.view) return false;
    const pid = Object.hasOwn(p.view, name) ? p.view[name] : p.view["?" + name];
    return pid !== null && pid !== undefined && this.select(name).pid !== pid;
  }
  // 私有依赖:沿父链找最近的、私有地提供 name 的祖先(Scoped 的 env)
  resolveLocal(f, name) {
    if (!this.scoped) return this.visible(name);
    if (f.mounted) return null; // 父链上的私有提供不在实例的上下文里
    for (let a = this.fibers.get(f.parent); a; a = this.fibers.get(a.parent))
      if (this.isPrivate(a.plugin, name)) return this.visible(this.ownKey(a, name));
    return null;
  }
  dispose(id) { const f = this.fibers.get(id); if (f) f.disposed = true; }
  reset(id) { const f = this.fibers.get(id); if (f && f.phase === "inactive") f.error = null; }
  // O-Restart:强制重新加载。加载中的放弃在途的程序,Active 的离开;之后照常卸载,target 在时再加载。
  // 返回是否生效(已 dispose、不在加载或 Active 时不生效)。
  // 在等异步获取的回答时,restart 推迟到获取提交(或失败)之后:在途的获取先落地(见 step)。
  restart(id) {
    this.voided = [];
    const f = this.fibers.get(id);
    if (!f || f.disposed || (f.phase !== "loading" && f.phase !== "active")) return false;
    if (this._inflight(f)) { f.restartAfter = true; return true; }
    if (f.phase === "loading") {
      if (f.wait) { f.give = { ks: f.wait.ks }; f.wait = null; }
      this._abandon(f); f.phase = "unloading";
    } else this._leave(f);
    return true;
  }

  // 资源自己结束(edsl/PROTOTYPE.md 10.56,见 withCrash):所在 fiber 外部失败。Active 的离开 Active(同 restart 的 _leave,
  // 在途事件照样作废),加载中的放弃加载;都记下种类 external 的失败,卸载完之后停在 Inactive,失败对卸载时的视图有效
  // (errors/ViewFail.v):依赖换了提供者或消失即清除、重新加载,restart 不起作用,reset 清除。正在等异步获取的,
  // 等它落地提交之后再失败(同 restart 的 restartAfter),所以在途的物理获取照样进撤销栈。
  // 演算里没有 Active 的 fiber 失败这一步;它读作"重载(O-Restart)之后,同一个视图下的加载在这个资源的获取处被外部拒绝"
  // 的缩写,区别只在不重放获取之前的前缀。返回是否记下了这次失败。
  crash(id, why) {
    const f = this.fibers.get(id);
    if (!f || f.disposed || f.error !== null) return false;
    if (f.phase === "loading") {
      if (this._inflight(f)) { f.crashAfter = why; return true; }
      this._abandon(f);
    } else if (f.phase === "active") this._leave(f);
    else return false;
    f.error = `crash: ${why}`; f.failKind = "external"; f.phase = "unloading";
    return true;
  }

  // O-React:对每个 Active 且挂了 event 处理器的 fiber,插入一个反应子 fiber
  emit(event, arg) {
    for (const f of [...this.fibers.values()]) {
      if (f.phase !== "active" || f.disposed) continue;
      for (const u of [...f.acc]) {
        if (u.kind !== "on" || u.event !== event) continue;
        const p = f.plugin;
        const a = freeze(arg);
        let child = {
          name: `${p.name}/on:${event}`, inject: p.inject, local: p.local ?? [], optional: p.optional,
          provide: [], exports: {}, body: () => u.handler(a), freer: p.freer, ...(p.host ? { host: p.host } : {}), // 宿主插件的反应同属那个宿主 (层目标等), 同适配层
        };
        if (u.scope) {
          const key = `${u.scope.name}#${u.scope.of(a)}`;
          child = { ...child, inject: [...p.inject, key], scope: { key, ports: u.scope.ports } };
        }
        const m = this._add(child, f.id, `${f.scope}/on:${event}#${this.next}`);
        f.acc.unshift({ kind: "spawn", child: m, react: true });
      }
    }
  }

  // 作用域 name 现有的实例:有可见提供者的导出名(core 模式下是绑定的键)`${name}#${i}`
  instances(name) {
    const pre = `${name}#`;
    const ns = new Set();
    if (this.scoped) {
      for (const m of this.fibers.values()) for (const n of Object.keys(this.exportsOf(m.plugin))) if (n.startsWith(pre)) ns.add(n);
    } else for (const k of this.bindings.keys()) if (k.startsWith(pre)) ns.add(k);
    return [...ns].filter((n) => (this.scoped ? this.select(n).pid : this.visible(n)) !== null)
      .map((n) => n.slice(pre.length)).sort();
  }
  // Active 的 fiber 上每个 each:给还没有成员的现有实例实化一个成员(一步一个)
  _each(f) {
    if (f.disposed) return null;
    for (const u of f.acc) {
      if (u.kind !== "each") continue;
      for (const i of this.instances(u.scope.name)) {
        if (u.members.has(i)) continue;
        const p = f.plugin, key = `${u.scope.name}#${i}`;
        const child = {
          name: `${p.name}/each:${key}`, inject: [...p.inject, key], local: p.local ?? [], optional: p.optional,
          provide: [], exports: {}, body: () => u.handler(i), freer: p.freer, scope: { key, ports: u.scope.ports ?? [] },
          ...(p.host ? { host: p.host } : {}),
        };
        const m = this._add(child, f.id, `${f.scope}/each:${key}`);
        u.members.set(i, m);
        f.acc.unshift({ kind: "spawn", child: m });
        return `each ${key}#${m}`;
      }
    }
    return null;
  }

  visible(key) {
    const b = this.bindings.get(key);
    if (!b) return null;
    const o = this.fibers.get(b.owner);
    return o && o.phase === "active" ? b.pid : null;
  }
  target(f) {
    if (f.disposed) return null;
    const w = {};
    for (const k of f.plugin.inject) {
      if (layers.targetOf(f.plugin.host, k)) continue; // 层目标:由所有者持有,总在场
      const p = this.resolveGlobal(f, k);
      if (p === null) return null;
      w[k] = p;
    }
    for (const k of f.plugin.local ?? []) {
      const p = this.resolveLocal(f, k);
      if (p === null) return null;
      w[k] = p;
    }
    for (const k of f.plugin.optional) {
      const p = this.resolveGlobal(f, k); // 可能为 null:不在场
      // 子 fiber 的可选名同样继承父 fiber 的选择(keys/theories/KeysOptional.v 的 expected):父 fiber 选了的、现在已过时的,
      // 是过时而不是不在场,target 为 ⊥,与必需的导出依赖相同(起初读作不在场,子 fiber 照样开始;与 KeysOptional.v 的对拍查出)
      if (p === null && this.staleInherited(f, k)) return null;
      w["?" + k] = p;
    }
    return w;
  }
  // ---- 诊断:为什么没在运行(theories/Structured.v 的 blame_chain)
  //
  // why(id) 给出一棵原因树:fiber 停在 Inactive 而没有失败时,它声明的某个依赖没有可见的提供者,原因只有几种——
  // 没有任何 fiber 提供它(missing)、提供者失败了、提供者自己也停着(递归,沿秩向下,所以有限)。键卫生之下还多
  // 三种:导出名的最高优先级并列(tie,K4)、子 fiber 继承的选择过时(stale)、父 fiber 不在运行(parent)。
  // 定理在落定的状态上说这些原因是完整的;状态还在变时,提供者可能正在加载或卸载(transient)。
  why(id, seen = new Set()) {
    const f = this.fibers.get(id);
    if (!f) return { fiber: id, status: "gone" };
    const node = { fiber: id, name: f.plugin.name, scope: f.scope };
    if (seen.has(id)) return { ...node, status: "cycle" };
    seen = new Set(seen).add(id);
    if (f.phase === "active") return { ...node, status: "active" };
    // 停在 await 上:与没开始的 fiber 一样说明这个键为什么不在
    if (f.phase === "loading" && f.awaiting && !f.wait) {
      const r = this._blockers({ ...f, plugin: { ...f.plugin, inject: [f.awaiting], optional: [], local: [] } }, seen);
      return { ...node, status: "awaiting", key: f.awaiting, reasons: r };
    }
    if (f.phase !== "inactive") return { ...node, status: "transient", phase: f.phase };
    if (f.error !== null) return { ...node, status: "failed", failure: this.failure(id) };
    if (f.disposed) return { ...node, status: "disposed" };
    if (this.target(f) !== null) return { ...node, status: "ready" }; // 可以开始,只是还没走到
    return { ...node, status: "blocked", reasons: this._blockers(f, seen) };
  }
  _exporters(name) {
    return [...this.fibers.values()].filter((m) =>
      this.scoped ? Object.hasOwn(this.exportsOf(m.plugin), name) : m.plugin.provide.includes(name));
  }
  _blockers(f, seen) {
    const rs = [];
    for (const k of f.plugin.inject) {
      if (layers.targetOf(f.plugin.host, k)) continue;
      if (this.resolveGlobal(f, k) === null) rs.push(this._globalReason(f, k, seen));
    }
    for (const k of f.plugin.local ?? []) {
      if (this.resolveLocal(f, k) !== null) continue;
      let a = this.fibers.get(f.parent);
      while (a && !this.isPrivate(a.plugin, k)) a = this.fibers.get(a.parent);
      rs.push(a ? { kind: "providers", key: k, local: true, providers: [this.why(a.id, seen)] }
                : { kind: "missing", key: k, local: true });
    }
    for (const k of f.plugin.optional)
      if (this.resolveGlobal(f, k) === null && this.staleInherited(f, k)) rs.push({ kind: "stale", key: k });
    return rs;
  }
  _globalReason(f, k, seen) {
    const sc = f.plugin.scope;
    if (this.scoped && f.parent !== null && !f.mounted && !(sc && sc.key === k)) {
      const p = this.fibers.get(f.parent);
      if (!p || !p.view) return { kind: "parent", key: k, parent: p ? this.why(p.id, seen) : { fiber: f.parent, status: "gone" } };
      if (!Object.hasOwn(p.view, k) && !Object.hasOwn(p.view, "?" + k)) return { kind: "undeclared", key: k };
      return { kind: "stale", key: k };
    }
    const sel = this.scoped ? this.select(k) : { tie: false, cands: [] };
    if (sel.tie) {
      const top = Math.max(...sel.cands.map((c) => c.prio));
      return { kind: "tie", key: k, prio: top,
               candidates: sel.cands.filter((c) => c.prio === top).map((c) => this.fibers.get(c.fiber).plugin.name) };
    }
    const ex = this._exporters(k);
    if (ex.length === 0) return { kind: "missing", key: k };
    return { kind: "providers", key: k, providers: ex.map((m) => this.why(m.id, seen)) };
  }
  // why 的文字形式,一行一个原因,按层缩进
  explain(id) {
    const lines = [];
    const show = (n, ind) => {
      const who = n.name ?? `#${n.fiber}`;
      const head = {
        active: `${who} is running`,
        transient: `${who} is ${n.phase}`,
        failed: `${who} failed (${n.failure?.kind}: ${n.failure?.why})`,
        disposed: `${who} was disposed`,
        ready: `${who} can start (not settled yet)`,
        gone: `${who} is gone`,
        cycle: `${who} (already shown above)`,
        blocked: `${who} is not running`,
        awaiting: `${who} is loading, waiting for ${n.key}`,
      }[n.status];
      lines.push(" ".repeat(ind) + head);
      for (const r of n.reasons ?? []) {
        const pad = " ".repeat(ind + 2), key = r.local ? `private ${r.key}` : r.key;
        if (r.kind === "missing") lines.push(`${pad}needs ${key}: no fiber provides it`);
        else if (r.kind === "tie") lines.push(`${pad}needs ${key}: ${r.candidates.join(", ")} tie at priority ${r.prio}, so none is chosen`);
        else if (r.kind === "stale") lines.push(`${pad}needs ${key}: the parent's choice is stale; it reloads with its parent`);
        else if (r.kind === "undeclared") lines.push(`${pad}needs ${key}: the parent does not declare it`);
        else if (r.kind === "parent") { lines.push(`${pad}needs ${key} through its parent:`); show(r.parent, ind + 4); }
        else if (r.kind === "providers") {
          lines.push(`${pad}needs ${key}, provided by:`);
          for (const p of r.providers) show(p, ind + 4);
        }
      }
    };
    show(this.why(id), 0);
    return lines.join("\n");
  }
  installed(f) { return f.phase !== "inactive"; }
  resolvedBy(pid, except) {
    for (const f of this.fibers.values())
      if (f.id !== except && this.installed(f) && f.view &&
          Object.values(f.view).includes(pid)) return true;
    return false;
  }
  hasChildren(id) {
    for (const f of this.fibers.values()) if (f.parent === id) return true;
    return false;
  }

  // 单步;返回描述,不可走时返回 null
  // begin = false 时不开始加载(耐心调度先试别的步);其余步照常
  step(id, { begin = true } = {}) {
    const f = this.fibers.get(id);
    const t = this.target(f);
    switch (f.phase) {
      case "inactive":
        if (f.disposed && !this.hasChildren(id)) { this.fibers.delete(id); return "remove"; }
        if (f.upgradeTo && !this.hasChildren(id)) {
          const { plugin, data } = f.upgradeTo;
          f.upgradeTo = null; f.plugin = plugin; f.error = null;
          if (data) this.data.set(f.scope, freeze(data)); else this.data.delete(f.scope);
          return `upgrade ${plugin.name}`;
        }
        // 失败只对它所在的视图有效(errors/ViewFail.v 的 VClear):target 不再是卸载时的视图
        // (某个依赖换了提供者、消失,或 fiber 已 dispose)就清除失败,之后照常加载。
        if (f.error !== null && !sameView(t, f.fview)) { f.error = null; return "clear"; }
        if (!f.disposed && f.error === null && t !== null) {
          if (!begin) return null;
          f.phase = "loading"; f.view = t; f.acc = []; f.last = undefined; this._recount(f);
          f.gen = this._startBody(f);
          return "begin";
        }
        return null;
      case "loading":
        if (f.wait) return this._waitStep(f);
        if (f.threads) return this._parStep(f, t);
        if (f.pending?.ext) {
          // 在等外部读取的回答:同下面的异步获取,回答到来之前 fiber 什么也不做,到来后在这一步里继续或失败
          const a = f.pending.ext;
          if (!a.settled) return null;
          f.pending = null;
          const r = this._answer(f, a);
          if (f.restartAfter && f.phase === "loading") { f.restartAfter = false; this._abandon(f); f.phase = "unloading"; return `${r}, restart`; }
          f.restartAfter = false;
          return r;
        }
        if (f.pending) {
          // 在等异步获取的回答:回答到来之前 fiber 什么也不做,转去卸载(divert)与 restart 也等着;
          // 到来后在这一步里提交或失败。这一步就是演算里那一个原子的 LStep,只是它在宿主里要花时间:
          // 在途的获取先落地,之后照常转去卸载,由撤销栈释放(核心的 may_step 本来就让在途的一步在目标
          // 变了之后落地,Cordis 也这样做)。所以每个物理获取都进过撤销栈,#11 的精确结局直接适用,
          // 不需要另外的补偿。代价是卸载要等回答;connect 有获取超时,等待有上界。
          const p = f.pending;
          if (!p.settled) return null;
          f.pending = null;
          if (!p.ok) { f.restartAfter = false; f.crashAfter = null; return this._fail(f, `acquire: ${p.err?.message ?? p.err}`); }
          const r = this._commit(f, p.mod, p.value);
          this._mark(f); // 异步获取在这里才进撤销栈: 同样记下续点 (资源项可以被回卷留下)
          if (f.crashAfter) {
            const why = f.crashAfter;
            f.crashAfter = null; f.restartAfter = false;
            this._abandon(f); f.error = `crash: ${why}`; f.failKind = "external"; f.phase = "unloading";
            return `${r}, crash`;
          }
          if (f.restartAfter) { f.restartAfter = false; this._abandon(f); f.phase = "unloading"; return `${r}, restart`; }
          return r;
        }
        if (!sameView(t, f.view)) {
          const ks = this._rewindKeys(f);
          this._abandon(f); f.phase = "unloading";
          if (ks) { f.rew = { ks }; return `rewind ${ks.join(",")} divert`; }
          return "divert";
        }
        if (f.awaiting) return null; // 等的键还不在:不走
        return this._run(f);
      case "active":
        if (!sameView(t, f.view)) {
          const ks = this._rewindKeys(f);
          this._leave(f);
          if (ks) { f.rew = { ks }; return `rewind ${ks.join(",")} leave`; }
          return "leave";
        }
        return this._each(f);
      case "unloading": {
        if (f.catching && f.disposed) f.catching = null;
        if (f.catching && f.acc.length === f.catching.depth) {
          const { handler, outer } = f.catching;
          f.catching = null; f.error = null; f.failKind = null;
          f.phase = "loading"; f.last = undefined; this._recount(f);
          f.frames = outer;
          f.gen = freerGen(handler, false, this._ctl(f));
          return "catch";
        }
        if (f.rew && !f.disposed && keptBy(f.rew.ks, f.acc)) {
          const { ks } = f.rew;
          f.rew = null;
          return this._resumeFrom(f, ks, ks, "done");
        }
        if (f.give && !f.disposed) {
          const ks2 = this._changedKeys(f, f.give.ks);
          if (ks2.length > 0 && keptBy(ks2, f.acc)) {
            const { ks } = f.give;
            f.give = null;
            return this._resumeFrom(f, ks.concat(ks2), ks2, `deeper ${ks2.join(",")}`);
          }
        }
        const r = this._undo(f);
        if (r === "unloaded") { f.rew = null; f.give = null; f.catching = null; }
        return r;
      }
    }
  }
  // ---- 局部回卷(theories/Ext/Rewind.v,edsl/FREER.md 第 21 节)
  // 声明 rewind 的 freer 插件,作为根 fiber,target 变了只撤到不再碰变了的键(es_rewind、es_done),
  // 提供东西的也回卷(Rewind.v 2026-12-27 起,cordis-rocq e5dd5ee:es_rewind 问的是 TotF,EDSL 的 provide 由分析保证走完必提供):
  // keptBy 不留 provide 项,所以提供项总被撤掉;撤到它要走 _undo 的守卫 held,等依赖者卸载(离开 active 时 visible 已不给它们),
  // 守卫在前,依赖者看到的始终是完整的提供者。终止性(Ext/RewindTerm.v)对提供者也成立。
  // spawn 过的也回卷(Rewind.v 2026-12-27 起的 es_retire):keptBy 不留 spawn 项,_undo 撤到它时先处置子 fiber(LRetireChild)、
  // 等子 fiber 卸载并移除,再撤这一项;所以续上时撤销栈里没有 spawn 项,续上以后的 spawn 照常起新的子 fiber。
  // 回卷之后带着没撤的 put 等在 Loading(f.wait,视图去掉那些键):变了的键回来、留下的键没变,就从撤到的地方继续(es_resume);
  // 留下的键变了、被 dispose 或 restart 就放弃(es_give,f.give),全部卸载,途中又能撤到只碰新变的键时再等(es_deeper)。
  // 变了的键:声明的依赖里,现在的解析与视图里不同的(skip 里的不算)
  _changedKeys(f, skip = []) {
    // 层目标由所有者持有、总在场, 不进视图 (同 target), 不算变了的键
    const ks = f.plugin.inject.filter((k) => !skip.includes(k) && !layers.targetOf(f.plugin.host, k) && this.resolveGlobal(f, k) !== f.view[k]);
    // 可选键(第 26 节的 await 等的就是它):不在场与在场之间的变化,或换了提供者
    for (const k of f.plugin.optional) if (!skip.includes(k) && this.resolveGlobal(f, k) !== f.view["?" + k]) ks.push(k);
    return ks;
  }

  _rewindKeys(f) {
    const p = f.plugin;
    if (!(p.rewind || f.awaiting) || !p.freer || f.parent !== null || f.disposed) return null;
    const ks = this._changedKeys(f);
    return ks.length > 0 ? ks : null;
  }
  // 按撤销栈里留下的项重新数:第几次 spawn (子 fiber 的作用域 `${scope}/${j}`) 与各层目标的第几个 put (全序的决胜 seq)。
  // 规定是 j 数程序到这一处为止的 spawn (keys/theories/Scoped.v 的 lift),撤掉的不算,所以开始加载、回卷以后续上、
  // catch 撤到选择点时都要重数;否则回卷后子 fiber 的作用域往后数,与整个重新加载的结果不同。
  // 反应与 each 的成员也是 spawn 项,但只在 active 时才有,这三处的栈里都没有
  _recount(f) {
    f.spawns = 0; f.lseq = new Map();
    for (const u of f.acc) {
      if (u.kind === "spawn") f.spawns++;
      else if (u.kind === "layer") for (const { key } of u.info.members) f.lseq.set(key, (f.lseq.get(key) ?? 0) + 1);
    }
  }
  // 回到 Loading:已去掉的键共 ks,这次去掉 drop;从撤销栈顶那一项记下的节点继续(栈空就从头)
  _resumeFrom(f, ks, drop, msg) {
    f.wait = { ks }; f.awaiting = null;
    f.phase = "loading"; this._recount(f);
    f.view = dropView(f.view, drop);
    f.last = f.acc.length > 0 ? f.acc[0].out : undefined;
    f.frames = f.acc.length > 0 ? [...(f.acc[0].frames ?? [])] : [];
    f.gen = f.acc.length > 0 ? freerGen(f.acc[0].at, true, this._ctl(f)) : this._startBody(f);
    return msg;
  }
  // ---- 局部 catch(theories/Ext/Catch.v,edsl/FREER.md 第 22 节)
  _startBody(f) {
    f.frames = [];
    return f.plugin.freer ? freerGen(f.plugin.body(), false, this._ctl(f)) : f.plugin.body();
  }
  _ctl(f) {
    return (ins) => {
      if (ins.op === "try") f.frames.push({ depth: f.acc.length, handler: ins.handler });
      else f.frames.pop();
    };
  }
  // Catch.v 的 cs_catch 的前提:没 dispose;失败是程序失败或操作失败(外部失败不接)。子 fiber(反应、spawn 出来的)、提供东西的、
  // 持有 spawn 项的都接(Catch.v 2026-12-27 起,cordis-rocq 2a4193c):撤到选择点走的是 _undo,守卫照旧,提供项等依赖者卸载,
  // spawn 项先处置子 fiber、等它移除;选择点之前的项(提供与 spawn 项在内)留着
  _catchable(f) {
    return !f.disposed && (f.failKind === "program" || f.failKind === "operation");
  }
  // ---- 试运行(edsl/FREER.md 第 23 节):按现在的状态把一个插件的加载走一遍,不改状态、不执行效应,交回会走的每条指令、结局
  // 与留下的效应。what 是已安装的 fiber 的 id(当作它此刻从头加载:自己现有的绑定不算冲突),或一个插件对象(当作此刻装上的根)。
  // put、provide、spawn、on、each 只记下;emit 不投递,updateData 不写;资源不获取,句柄是占位(DSL 只能把它交给载荷);
  // ext 用记住的回答,没有就停下(outcome "needs-world")。选择点照 rt.js 的规则接住失败(_catchable)。
  // 预测成立的条件:从现在到这个 fiber 加载完,别的 fiber 一步也不走(演算里 fiber 自己的 LStep 只看视图与绑定)
  dryRun(what, { instance = null, limit = 10000 } = {}) {
    const real = typeof what === "number" ? this.fibers.get(what) : null;
    if (typeof what === "number" && !real) throw new Error(`dryRun: no fiber ${what}`);
    const plugin = real ? real.plugin : what;
    const f = real
      ? { id: real.id, plugin, parent: real.parent, scope: real.scope, mounted: real.mounted, disposed: real.disposed }
      : { id: null, plugin, parent: null, scope: String(instance ?? plugin.name), mounted: false, disposed: false };
    const steps = [], effects = [], own = new Map();
    const done = (outcome, extra = {}) => ({ outcome, view: f.view ?? null, steps, effects: outcome === "failed" ? [] : effects.map((e) => ({ ...e })), ...extra });
    f.view = this.target(f);
    if (f.view === null) return done("blocked", { why: f.disposed ? "disposed" : "a dependency has no visible provider" });
    let frames = [];
    const ctl = (ins) => { if (ins.op === "try") frames.push({ depth: effects.length, handler: ins.handler }); else frames.pop(); };
    let gen = plugin.freer ? freerGen(plugin.body(), false, ctl) : plugin.body();
    let last;
    const resolve = (name) => {
      if (plugin.inject.includes(name) || plugin.optional.includes(name) || (plugin.local ?? []).includes(name)) {
        const want = f.view[name] ?? f.view["?" + name];
        if (want === null || want === undefined) return null;
        const b = this.bindings.get(this.byPid.get(want));
        return b && b.pid === want ? b : null;
      }
      if (plugin.provide.includes(name)) return own.has(name) ? { F: own.get(name) } : null;
      return undefined;
    };
    // 失败:有开着的选择点且照 rt.js 会接,就撤到它的栈深、走 handler;否则整个卸载,什么也不留
    const fail = (why, kind = "operation") => {
      steps.push(`fail: ${why}`);
      const catchable = plugin.freer && frames.length > 0 && !f.disposed && (kind === "program" || kind === "operation");
      if (!catchable) return done("failed", { why, kind });
      const top = frames.pop();
      threads = null; cur = null;
      effects.length = top.depth;
      // 撤掉的 provide 不再算自己提供的(handler 可以再提供)
      own.clear();
      for (const e of effects) if (e.kind === "provide") own.set(e.name, e.value);
      steps.push("catch");
      gen = freerGen(top.handler, false, ctl);
      last = undefined;
      return null;
    };
    // par:同 rt.js 的默认挑法(轮流);在途的回答这里没有(ext 只用记住的)
    let threads = null, cur = null, parK = null, rr = 0;
    for (let n = 0; n < limit; n++) {
      if (threads) {
        const ready = threads.filter((th) => !th.done);
        if (ready.length === 0) { threads = null; cur = null; gen = freerGen(parK(undefined), false, ctl); last = undefined; steps.push("join"); continue; }
        cur = ready[rr++ % ready.length]; gen = cur.gen; last = cur.last;
      }
      let r;
      try { r = gen.next(last); } catch (e) { const o = fail(`exception: ${e.message}`, "program"); if (o) return o; continue; }
      if (r.done && cur) { cur.done = true; steps.push(`[t${cur.i}] branch done`); continue; }
      if (r.done) { steps.push("active"); return done("active"); }
      const ins = r.value;
      let o = null;
      last = undefined;
      switch (ins.op) {
        case "par": {
          if (!plugin.freer || !Array.isArray(ins.branches)) { o = fail("par: only in freer programs, with a list of branches", "program"); break; }
          const k = gen.at().next;
          if (cur) {
            gen = freerGen(chainFreer(ins.branches, k), false, cur ? noTryInPar : ctl);
            if (cur) cur.gen = gen;
            steps.push(`par ${ins.branches.length} (in order)`);
            break;
          }
          threads = ins.branches.map((b, i) => ({ i, gen: freerGen(b, false, noTryInPar), last: undefined, done: false }));
          parK = k; rr = 0;
          steps.push(`par ${ins.branches.length}`);
          break;
        }
        case "read": case "readOpt": {
          const b = resolve(ins.key);
          if (b === undefined) { o = fail(`undeclared key ${ins.key}`); break; }
          if (b === null && ins.op === "read") { o = fail(`cannot resolve ${ins.key}`); break; }
          last = b === null ? null : b.F;
          if (plugin.freer) effects.push({ kind: "read", name: ins.key });
          steps.push(`${ins.op} ${ins.key}`);
          break;
        }
        case "await": {
          const b = resolve(ins.key);
          if (b === undefined) { o = fail(`undeclared key ${ins.key}`); break; }
          if (b === null) return done("waits", { key: ins.key });
          last = b.F;
          if (plugin.freer) effects.push({ kind: "read", name: ins.key });
          steps.push(`await ${ins.key}`);
          break;
        }
        case "entry": {
          const sc = plugin.scope;
          const b = sc && typeof sc.key === "string" ? this.bindings.get(this.byPid.get(f.view[sc.key])) : null;
          if (!b) { o = fail(sc ? `cannot resolve ${sc.key}` : "entry outside a scoped child"); break; }
          last = b.F; steps.push(`entry ${sc.key}`);
          break;
        }
        case "data": {
          const fs = f.parent === null ? dataFields(plugin) : null;
          const d = real ? this.dataOf(real.id) : fs ? (this.data.has(f.scope) ? this.data.get(f.scope) : dataDefaults(fs)) : null;
          if (d === null) { o = fail("data: the root has no data declaration"); break; }
          last = freeze(d); steps.push("data");
          break;
        }
        case "updateData": steps.push("updateData (not written)"); break;
        case "put": {
          if (layers.targetOf(plugin.host, ins.key)) {
            if (!plugin.inject.includes(ins.key)) { o = fail(`undeclared key ${ins.key}`); break; }
            effects.push({ kind: "layer", name: ins.key, value: ins.value }); steps.push(`layer ${ins.key}`);
            break;
          }
          const sc = plugin.scope && plugin.scope.ports.includes(ins.key) ? plugin.scope : null;
          const b = resolve(sc ? sc.key : ins.key);
          if (!b) { o = fail(`cannot resolve ${sc ? sc.key : ins.key}`); break; }
          if (!sc) { try { checkContribution(ins.value); } catch (e) { o = fail(`put ${ins.key}: ${e.message}`); break; } }
          effects.push({ kind: "put", name: ins.key, value: ins.value }); steps.push(`put ${ins.key}`);
          break;
        }
        case "provide": {
          const b = this.bindings.get(this.ownKey(f, ins.key));
          if (!plugin.provide.includes(ins.key) || own.has(ins.key) || (b && b.owner !== f.id)) { o = fail(`EConflict ${ins.key}`); break; }
          own.set(ins.key, ins.value);
          effects.push({ kind: "provide", name: ins.key, value: ins.value }); steps.push(`provide ${ins.key}`);
          break;
        }
        case "spawn": {
          if (!this.scoped) {
            const clash = [...this.fibers.values()].find((g) => g.id !== f.id && ins.plugin.provide.some((k) => g.plugin.provide.includes(k)));
            if (clash) { o = fail(`EConflict spawn ${ins.plugin.provide.find((k) => clash.plugin.provide.includes(k))}`); break; }
          }
          effects.push({ kind: "spawn", name: ins.plugin.name }); steps.push(`spawn ${ins.plugin.name}`);
          break;
        }
        case "each": effects.push({ kind: "each", name: ins.scope?.name }); steps.push(`each ${ins.scope?.name}`); break;
        case "on": effects.push({ kind: "on", name: ins.event }); steps.push(`on ${ins.event}`); break;
        case "emit": steps.push(`emit ${ins.event} (not delivered)`); break;
        case "resource":
          last = Object.freeze({ dryRun: true });
          effects.push({ kind: "resource" }); steps.push("resource (not acquired)");
          break;
        case "ext": {
          let req;
          try { req = structuredClone(sourceReq(ins.req)); } catch (e) { o = fail(`ext: request is not data (${e.message})`, "program"); break; }
          const a = this.answers.get(`${plugin.name}\u0000${canon(req)}`);
          if (!a || !a.settled) return done("needs-world", { req });
          if (!a.ok) { o = fail(`external: ${a.why}`, "external"); break; }
          last = a.value; steps.push("ext (remembered)");
          break;
        }
        case "fail": o = fail(ins.why, "program"); break;
        default: o = fail(`bad instruction ${ins.op}`);
      }
      if (o) return o;
      if (cur) cur.last = last;
    }
    return done("limit");
  }
  _waitStep(f) {
    const { ks } = f.wait;
    if (f.disposed || this._changedKeys(f, ks).length > 0) {
      f.wait = null; f.give = { ks }; this._abandon(f); f.phase = "unloading";
      return "give divert";
    }
    const t = this.target(f);
    if (t !== null && sameView(dropView(t, ks), f.view)) { f.wait = null; f.view = t; return "resume"; }
    return null;
  }

  // 放弃加载只在没有在途获取时发生(step 先让它落地),所以这里不会丢下物理获取
  // Active -> Unloading;voidOnLeave 时处置还没开始的反应子 fiber(在途事件)
  _leave(f) {
    f.phase = "unloading";
    this.voided = [];
    if (!this.voidOnLeave) return;
    for (const u of f.acc) {
      if (u.kind !== "spawn" || !u.react) continue;
      const c = this.fibers.get(u.child);
      if (c && c.phase === "inactive" && !c.disposed) { c.disposed = true; this.voided.push(u.child); }
    }
  }
  _abandon(f) { if (f.gen) { try { f.gen.return(); } catch (_) {} f.gen = null; } f.threads = null; f.failAfter = null; f.awaiting = null; }
  _commit(f, mod, h) {
    const token = this.fresh();
    const hd = handle(h, mod);
    f.acc.unshift({ kind: "resource", mod, handle: h, hd, token, who: f.plugin.name });
    f.last = hd;
    return `resource #${token}`;
  }
  // 测试与宿主用:反复 settle,直到没有 fiber 在等异步获取
  async idle(opts) {
    for (;;) {
      this.settle(opts);
      const ps = [];
      for (const f of this.fibers.values()) {
        for (const p of [f.pending, ...(f.threads ?? []).map((th) => th.pending)]) {
          if (p?.ext && !p.ext.settled) ps.push(p.ext.done);
          else if (p && !p.ext && !p.settled) ps.push(p.done);
        }
      }
      if (ps.length === 0) return;
      await Promise.race(ps);
    }
  }
  // 失败的种类(errors/AsyncKind.v):external 外部拒绝,program 程序自己失败(fail、抛错),operation 操作失败
  // (操作被拒、获取失败、解析不了)。同一个世界下每个失败的 fiber 恰好一种,failure(id) 报告它。
  _fail(f, why, kind = "operation") {
    // 分支里的失败:这个分支停下,别的分支不再开始新指令;在途的回答都落地之后(_parStep)整个加载才失败
    if (f.inThread) { f.failAfter ??= { why, kind }; f.inThread.done = true; return `fail: ${why} (after in-flight)`; }
    this._abandon(f); f.error = why; f.failKind = kind; f.phase = "unloading"; return `fail: ${why}`;
  }
  failure(id) {
    const f = this.fibers.get(id);
    return f && f.error !== null ? { kind: f.failKind ?? "operation", why: f.error } : null;
  }
  // 外部世界(errors/Async.v):world c : E -> option R 是确定的输入,一次运行里同一个请求同一个回答。运行时按
  // (组件, 请求的规范序列化)记住回答,拒绝也记住,所以这一点按构造成立;重新读世界是编排者替换组件的事:
  // forgetWorld(组件名) 之后 restart。回答经结构化克隆后深冻结,程序只能交给对象语言的组合子(如 if 的条件)。
  get world() { return this._world; }
  set world(w) { this._world = withSources(w); this._rawWorld = w; }
  ask(name, req, watch = false) {
    const key = `${name}\u0000${canon(req)}`;
    if (this.answers.has(key)) { const a = this.answers.get(key); if (watch) this._watch(name, a); return a; }
    const a = { settled: false, ok: false, value: undefined, why: undefined, done: null, req };
    this.answers.set(key, a);
    const settle = (v) => {
      if (v === undefined) { a.why = "refused"; a.settled = true; return; }
      try { a.value = freeze(structuredClone(v)); a.ok = true; } catch (e) { a.why = `answer is not data (${e.message})`; }
      a.settled = true;
    };
    const refuse = (e) => { a.why = String(e?.message ?? e); a.settled = true; };
    if (!this._rawWorld && req?.kind !== "source") { refuse("no world"); return a; }
    if (watch) this._watch(name, a);
    let r;
    try { r = this.world(name, req); } catch (e) { refuse(e); return a; }
    if (r !== null && typeof r === "object" && typeof r.then === "function") a.done = Promise.resolve(r).then(settle, refuse);
    else settle(r);
    return a;
  }
  // observe 的订阅:每个记住的回答至多订阅一次(先 ext 后 observe 的同一个请求这时补上),回答被忘掉(forgetWorld)时取消。
  // 通知即 reconfigure([组件名]),记进 observed;之后照常 settle(宿主驱动)
  _watch(name, a) {
    if (a.unwatch || typeof this.world?.subscribe !== "function") return;
    a.unwatch = () => {};
    try {
      const u = this.world.subscribe(name, structuredClone(a.req), () => { if (!a.forgotten) this.observed.push(...this.reconfigure([name])); });
      if (typeof u === "function") a.unwatch = u;
    } catch (_) { /* 世界不肯订阅:与 ext 相同 */ }
  }
  _answer(f, a) {
    if (!a.ok) return this._fail(f, `external: ${a.why}`, "external");
    f.last = a.value;
    return "ext answered";
  }
  forgetWorld(name) {
    for (const [k, a] of [...this.answers]) {
      if (!k.startsWith(`${name}\u0000`)) continue;
      this.answers.delete(k);
      a.forgotten = true;
      if (a.unwatch) { try { a.unwatch(); } catch (_) { /* 取消订阅失败只是多一次通知 */ } }
    }
  }
  // 运行期会改的配置(edsl/PROTOTYPE.md 10.35):配置是外部世界的一部分,改了配置就是换了世界。reconfigure 把记住的
  // 每个回答重新问一遍(names 给出时只问这些组件),回答变了的组件才 forgetWorld 并 restart 它的全部 fiber,其余
  // 不动。所以重载的粒度是"读了变化的那一项的组件",连同依赖它所提供的键的 fiber;同一个世界下的执行照旧合流。
  // 回答没变的组件重载了也得到同一个状态(在重命名意义下),省掉。世界给出异步回答时按变了算。返回重载了的组件名。
  reconfigure(names = null) {
    const changed = new Set();
    for (const [k, a] of this.answers) {
      const name = k.slice(0, k.indexOf("\u0000"));
      if ((names && !names.includes(name)) || !a.settled || changed.has(name) || staleSource(a.req)) continue;
      let r;
      try { r = this.world ? this.world(name, a.req) : undefined; } catch (e) { r = undefined; }
      const was = a.ok ? canon(a.value) : null;
      const now = r !== null && typeof r === "object" && typeof r.then === "function" ? "<pending>"
        : r === undefined ? null : canon(r);
      if (was !== now) changed.add(name);
    }
    for (const name of changed) {
      this.forgetWorld(name);
      // 失败停着的(比如原来的回答是拒绝)清掉失败,按新世界重来
      for (const f of this.fibers.values()) if (f.plugin.name === name && !this.restart(f.id)) this.reset(f.id);
    }
    return [...changed].sort();
  }

  // 名字 -> 绑定:依赖查视图里的 pid(Scoped.keyof 的 dkey);自己提供的名字查自己的键(owner 必须是自己)
  _resolve(f, name) {
    if (f.plugin.inject.includes(name) || f.plugin.optional.includes(name) || (f.plugin.local ?? []).includes(name)) {
      const want = f.view[name] ?? f.view["?" + name];
      if (want === null || want === undefined) return null;
      const b = this.bindings.get(this.byPid.get(want));
      return b && b.pid === want ? b : null;
    }
    if (f.plugin.provide.includes(name)) {
      const b = this.bindings.get(this.ownKey(f, name));
      return b && b.owner === f.id ? b : null;
    }
    return undefined; // 未声明
  }

  // freer:每项记下交出它的节点、这条指令的输出和那时开着的选择点,回卷之后从这里续上(_resumeFrom)
  _mark(f) {
    if (!f.plugin.freer || !f.gen) return;
    f.acc[0].at = f.gen.at(); f.acc[0].out = f.last; f.acc[0].frames = [...f.frames];
    if (f.inThread) f.acc[0].par = true; // 分支里的项:回卷不从这里续(只记了一个分支的位置)
  }
  _run(f) {
    const n = f.acc.length;
    const msg = this._run1(f);
    if (f.acc.length > n) this._mark(f);
    this._armCatch(f);
    return msg;
  }
  // 加载中失败,且有开着的选择点:记下最内层的那个,卸载撤到它的栈深时转去 handler(unloading 的 catch)
  _armCatch(f) {
    if (f.plugin.freer && f.phase === "unloading" && f.error !== null && f.frames?.length > 0 && this._catchable(f)) {
      const top = f.frames[f.frames.length - 1];
      f.catching = { depth: top.depth, handler: top.handler, outer: f.frames.slice(0, -1) };
    }
    if (f.phase !== "loading") f.frames = [];
  }
  _run1(f) {
    let r;
    try { r = f.gen.next(f.last); } catch (e) { return this._fail(f, `exception: ${e.message}`, "program"); }
    if (r.done) {
      if (f.inThread) { f.inThread.done = true; f.gen = null; return "branch done"; }
      f.gen = null; f.phase = "active"; return "active";
    }
    const ins = r.value;
    switch (ins.op) {
      case "par": {
        if (!f.plugin.freer || !Array.isArray(ins.branches)) return this._fail(f, "par: only in freer programs, with a list of branches", "program");
        const k = f.gen.at().next;
        // 每个 fiber 上都交错 (theories/Ext/Par.v 的 ps_pick 对任何 Inactive fiber 成立); 只有分支里嵌套的 par 依次走 (chainFreer)
        if (f.inThread) {
          f.gen = freerGen(chainFreer(ins.branches, k), false, f.inThread ? noTryInPar : this._ctl(f));
          f.last = undefined;
          return `par ${ins.branches.length} (in order)`;
        }
        f.threads = ins.branches.map((b, i) => ({ i, gen: freerGen(b, false, noTryInPar), last: undefined, pending: null, done: false }));
        f.parK = k; f.parRR = 0;
        f.last = undefined;
        return `par ${ins.branches.length}`;
      }
      case "read": case "readOpt": {
        const b = this._resolve(f, ins.key);
        if (b === undefined) return this._fail(f, `undeclared key ${ins.key}`);
        if (b === null) {
          if (ins.op === "readOpt") {
            f.last = null;
            if (f.plugin.freer) f.acc.unshift({ kind: "read", name: ins.key });
            return `readOpt ${ins.key} = null`;
          }
          return this._fail(f, `cannot resolve ${ins.key}`);
        }
        f.last = b.F; // 恒等逆。生成器写的不入栈;freer 的入栈,回卷时据此知道后缀用过哪些键上读到的值(演算的 POp 都入栈)
        if (f.plugin.freer) f.acc.unshift({ kind: "read", name: ins.key });
        return `read ${ins.key}`;
      }
      case "await": {
        const b = this._resolve(f, ins.key);
        if (b === undefined) return this._fail(f, `undeclared key ${ins.key}`);
        if (b === null) {
          if (f.inThread) return this._fail(f, `await ${ins.key} inside a par branch`, "program");
          // 停在这里:生成器已交出这条指令,续上时从撤销栈顶记下的节点重走到它(freer),或整个重新加载
          f.awaiting = ins.key;
          return `await ${ins.key} (absent)`;
        }
        f.last = b.F;
        if (f.plugin.freer) f.acc.unshift({ kind: "read", name: ins.key });
        return `await ${ins.key}`;
      }
      case "entry": {
        const sc = f.plugin.scope;
        if (!sc || typeof sc.key !== "string") return this._fail(f, "entry outside a scoped child");
        const b = this._resolve(f, sc.key);
        if (!b) return this._fail(f, `cannot resolve ${sc.key}`);
        f.last = b.F;
        return `entry ${sc.key}`;
      }
      case "data": {
        const d = this.dataOf(f.id);
        if (d === null) return this._fail(f, "data: the root has no data declaration");
        f.last = freeze(d);
        return "data";
      }
      case "updateData": {
        const r = this.writeData(f.id, unwrap(ins.patch));
        f.last = undefined;
        return `updateData ${r}`;
      }
      case "put": {
        // 层目标:往所有者加一层。标记是本 fiber 的作用域,seq 是本次加载里对这个目标的第几个 put(全序的决胜);
        // 对象目标的 put 落到几个成员上,每个成员按自己的计数取 seq(layers.js 的 putLayer),只在 put 被接受时计数
        const lt = layers.targetOf(f.plugin.host, ins.key);
        if (lt) {
          if (!f.plugin.inject.includes(ins.key)) return this._fail(f, `undeclared key ${ins.key}`);
          const token = this.fresh();
          const cell = { revoked: false, who: `${f.plugin.name} put ${ins.key}#${token}` };
          const seq = (name) => { const s = f.lseq.get(name) ?? 0; f.lseq.set(name, s + 1); return s; };
          let undo;
          try { undo = layers.putLayer(lt, { tag: f.scope, seq, value: seal(ins.value, cell) }); }
          catch (e) { return this._fail(f, `put ${ins.key}: ${e.message}`); }
          // info 只供观察(difftest/layers 的对拍按累加器里的层重算 eff);members 是这次 put 落到的各个目标
          const members = undo.layers.map((l) => ({ key: l.target, seq: l.seq, prio: l.prio }));
          f.acc.unshift({ kind: "layer", undo, cell, info: { key: ins.key, tag: f.scope, seq: members[0].seq, prio: ins.value.prio ?? 0, value: ins.value, members } });
          f.last = undefined;
          return `layer ${ins.key}#${token}`;
        }
        // 作用域端口:落到作用域实例的条目上,贡献记下端口名
        const sc = f.plugin.scope && f.plugin.scope.ports.includes(ins.key) ? f.plugin.scope : null;
        const key = sc ? sc.key : ins.key;
        const b = this._resolve(f, key);
        if (!b) return this._fail(f, `cannot resolve ${key}`);
        const token = this.fresh();
        const cell = { revoked: false, who: `${f.plugin.name} put ${ins.key}#${token}` };
        if (!sc) { try { checkContribution(ins.value); } catch (e) { return this._fail(f, `put ${ins.key}: ${e.message}`); } }
        // 标记由运行时填:贡献者 fiber 的作用域(贡献键的 H3)
        b.C.push({ token, tag: f.scope, owner: f.id, value: seal(sc ? { port: ins.key, value: ins.value } : ins.value, cell) });
        f.acc.unshift({ kind: "put", key: this.byPid.get(b.pid), name: ins.key, pid: b.pid, token, cell });
        f.last = undefined;
        return `put ${ins.key}#${token}`;
      }
      case "provide": {
        // scoped:写自己的键,别的 fiber 碰不到,只剩"同一 fiber 重复提供"(核心的 HProv)
        const key = this.ownKey(f, ins.key);
        if (!f.plugin.provide.includes(ins.key) || this.bindings.has(key))
          return this._fail(f, `EConflict ${ins.key}`);
        const pid = this.fresh();
        const cell = { revoked: false, who: `${f.plugin.name} provide ${ins.key}@${pid}` };
        this.bindings.set(key, { pid, owner: f.id, F: seal(ins.value, cell), C: [] });
        this.byPid.set(pid, key);
        f.acc.unshift({ kind: "provide", key, pid, cell });
        f.last = undefined;
        return `provide ${ins.key}@${pid}`;
      }
      case "spawn": {
        if (ins.mount && (!f.plugin.scope || typeof f.plugin.scope.key !== "string")) return this._fail(f, "mount outside a scoped child");
        // scoped:子 fiber 的作用域是新的,spawn 从不冲突(ScopedSafety.spawn_ok)
        if (!this.scoped)
          for (const g of this.fibers.values())
            for (const k of ins.plugin.provide)
              if (g.plugin.provide.includes(k)) return this._fail(f, `EConflict spawn ${k}`);
        const m = this._add(ins.plugin, f.id, `${f.scope}/${f.spawns++}`);
        if (ins.mount) this.fibers.get(m).mounted = true;
        f.acc.unshift({ kind: "spawn", child: m });
        f.last = undefined;
        return `spawn ${ins.plugin.name}#${m}`;
      }
      case "each": {
        if (!ins.scope || typeof ins.scope.name !== "string" || !Array.isArray(ins.scope.ports ?? []))
          return this._fail(f, "each: scope must be { name, ports }");
        f.acc.unshift({ kind: "each", scope: ins.scope, handler: ins.handler, members: new Map() });
        f.last = undefined;
        return `each ${ins.scope.name}`;
      }
      case "emit": {
        if (typeof ins.event !== "string") return this._fail(f, "emit: event must be a string");
        this.emit(ins.event, ins.value);
        f.last = undefined;
        return `emit ${ins.event}`;
      }
      case "on": {
        f.acc.unshift({ kind: "on", event: ins.event, handler: ins.handler, scope: ins.scope });
        f.last = undefined;
        return `on ${ins.event}`;
      }
      case "resource": {
        let h;
        try { h = withCrash((why) => this.crash(f.id, why), () => ins.mod.acquire(...ins.args.map(unwrap)), () => f.phase === "active"); }
        catch (e) { return this._fail(f, `acquire: ${e.message}`); }
        if (h !== null && typeof h === "object" && typeof h.then === "function") {
          // 异步获取:这一步只发出请求(演算的外部读取),回答到来后的那一步才提交或失败
          // (errors/DESIGN.md D6 的 prepare/commit)。等回答期间 fiber 不走,见 step 的 loading。
          const p = { mod: ins.mod, settled: false, ok: false, value: undefined, err: undefined };
          p.done = Promise.resolve(h).then((v) => { p.ok = true; p.value = v; }, (e) => { p.err = e; })
            .then(() => { p.settled = true; });
          f.pending = p;
          return "acquire (pending)";
        }
        return this._commit(f, ins.mod, h);
      }
      case "ext": {
        let req;
        try { req = structuredClone(sourceReq(ins.req)); } catch (e) { return this._fail(f, `ext: request is not data (${e.message})`, "program"); }
        const a = this.ask(f.plugin.name, req, ins.watch === true);
        if (!a.settled) { f.pending = { ext: a }; return "ext (pending)"; }
        return this._answer(f, a);
      }
      case "fail":
        return this._fail(f, ins.why, "program");
      default:
        return this._fail(f, `bad instruction ${ins.op}`);
    }
  }

  // ---- fiber 内的并发(theories/Ext/Par.v,edsl/FREER.md 第 25 节)
  _settled(p) { return p.ext ? p.ext.settled : p.settled; }
  _inflight(f) { return !!f.pending || (f.threads ?? []).some((th) => th.pending); }
  // 在分支 th 里做 fn:把分支的程序、上一步输出、在途的回答换到 fiber 上,做完换回去
  _inThread(f, th, fn) {
    f.inThread = th; f.gen = th.gen; f.last = th.last; f.pending = th.pending;
    let msg;
    try { msg = fn(); } finally {
      th.gen = f.gen; th.last = f.last; th.pending = f.pending;
      f.inThread = null; f.gen = null; f.pending = null; f.last = undefined;
    }
    return `[t${th.i}] ${msg}`;
  }
  // 在途的回答落地(同 step 的 loading 里不分支的情形):ext 交回回答或外部失败,异步获取提交或失败
  _land(f) {
    const p = f.pending;
    f.pending = null;
    if (p.ext) return this._answer(f, p.ext);
    if (!p.ok) return this._fail(f, `acquire: ${p.err?.message ?? p.err}`);
    return this._commit(f, p.mod, p.value);
  }
  _parStep(f, t) {
    const ths = f.threads;
    // 先让到了的回答落地:这一步就是那个分支的那条指令(在交错里它排在这里)
    for (const th of ths) if (th.pending && this._settled(th.pending)) return this._inThread(f, th, () => this._land(f));
    const stop = f.failAfter || f.restartAfter || f.crashAfter || !sameView(t, f.view);
    if (stop && ths.some((th) => th.pending)) return null; // 等在途的落地,不再开始新指令
    if (f.failAfter) { const { why, kind } = f.failAfter; f.threads = null; f.failAfter = null; const m = this._fail(f, why, kind); this._armCatch(f); return m; }
    if (f.crashAfter) { const why = f.crashAfter; f.crashAfter = null; f.restartAfter = false; this._abandon(f); f.error = `crash: ${why}`; f.failKind = "external"; f.phase = "unloading"; return "crash"; }
    if (f.restartAfter) { f.restartAfter = false; this._abandon(f); f.phase = "unloading"; return "restart"; }
    if (!sameView(t, f.view)) { this._abandon(f); f.phase = "unloading"; return "divert"; }
    const ready = ths.filter((th) => !th.done && !th.pending);
    if (ready.length === 0) {
      if (ths.some((th) => th.pending)) return null;
      f.threads = null;
      f.gen = freerGen(f.parK(undefined), false, this._ctl(f)); f.parK = null; f.last = undefined;
      return "join";
    }
    const th = this.pickThread ? ready[Math.floor(this.pickThread() * ready.length)] : ready[f.parRR++ % ready.length];
    return this._inThread(f, th, () => this._run(f));
  }

  _undo(f) {
    if (f.acc.length === 0) { f.phase = "inactive"; f.fview = f.view; f.view = null; return "unloaded"; }
    // 守卫(演算的 held):还有别的已安装 fiber 解析本 fiber 的某个 provide 时,一项也不撤销,
    // 依赖者面对的始终是完整的提供者。只在撤到 provide 那一项时才查,依赖者会看到撤了一半的效应。
    if (f.acc.some((u) => u.kind === "provide" && this.resolvedBy(u.pid, f.id))) return null;
    const u = f.acc[0];
    switch (u.kind) {
      case "put": {
        const b = this.bindings.get(u.key);
        if (b && b.pid === u.pid) b.C = b.C.filter((c) => c.token !== u.token);
        u.cell.revoked = true;
        break;
      }
      case "provide":
        if (this.resolvedBy(u.pid, f.id)) return null; // 守卫:等依赖者卸载
        this.bindings.delete(u.key);
        this.byPid.delete(u.pid);
        u.cell.revoked = true;
        break;
      case "spawn": {
        const c = this.fibers.get(u.child);
        if (c) {
          if (!c.disposed) { c.disposed = true; return `retire #${u.child}`; }
          return null; // 等子 fiber 被移除
        }
        break;
      }
      case "on": case "each": case "read": break;
      case "layer": u.undo(); u.cell.revoked = true; break;
      case "resource":
        release(u.hd);
        try {
          u.mod.release(u.handle);
          this.released.push(u.token);
        } catch (e) {
          this.leaked.push({ token: u.token, who: u.who, why: String(e?.message ?? e) });
        }
        break;
    }
    f.acc.shift();
    return `undo ${u.kind}`;
  }

  // 调度:random 为 null 时按编号顺序;否则用给定种子随机挑可走的 fiber
  // onStep(id, msg):每走一步之后调用(测试在开始与转为 Active 处查 Fresh)
  settle({ seed = null, limit = 20000, onStep = null } = {}) {
    const rnd = seed === null ? null : mulberry32(seed);
    for (let n = 0; n < limit; n++) {
      const ids = [...this.fibers.keys()].sort((a, b) => a - b);
      if (rnd) {
        for (let i = ids.length - 1; i > 0; i--) {
          const j = Math.floor(rnd() * (i + 1)); [ids[i], ids[j]] = [ids[j], ids[i]];
        }
      }
      let moved = false;
      // 耐心:先走开始加载以外的步;都走不动、也没有 fiber 在加载或卸载(含在等异步回答的)时,才开始一个
      const pass = (begin, over = ids) => {
        for (const id of over) {
          const msg = this.step(id, { begin });
          if (msg) { this.log.push(`#${id} ${msg}`); if (onStep) onStep(id, msg); return true; }
        }
        return false;
      };
      if (this.patient) {
        moved = pass(false);
        // 键卫生下等导出者(keys/theories/KeysPatient.v 的 KPatient,edsl/EDSL.md 19.2):要开始的 fiber 与每个 Active 的
        // fiber 都受保护时才开始,免得依赖者先按低优先级的选择加载、更高的导出者上来以后再重来一次。都挡住时照常开始,记一次 fallbacks
        if (!moved && ![...this.fibers.values()].some((f) => (f.phase === "loading" && !f.wait && !f.awaiting) || f.phase === "unloading")) {
          const allOk = !this._unguardedActive();
          moved = (allOk && pass(true, ids.filter((id) => this._guarded(this.fibers.get(id)))));
          if (!moved) { moved = pass(true); if (moved && this.providersFirst && this.scoped) this.fallbacks++; }
        }
      } else moved = pass(true);
      if (!moved) return n;
    }
    throw new Error("settle: no quiescence");
  }

  // 守卫(KeysPatient.v 的 Unthreat):导出名 name 上,每个还可能变成 Active 的 fiber(不 Active、没失败,Pending),
  // 连同它可能 spawn 出的插件,若导出 name,优先级都严格低于某个在场的候选。可能 spawn 谁取 plugin.spawns(静态的上界,
  // 插件对象可选的字段);没给就只算插件自己。与演算的一处不同:rt.js 里失败的 fiber 在 target 变了以后会清掉错误重来(step 的
  // "clear"),演算要 O-Reset;这里照演算,把失败的当作不会再上来
  _spawnClosure(plugin) {
    const seen = new Set(), todo = [plugin];
    while (todo.length) { const p = todo.pop(); if (seen.has(p)) continue; seen.add(p); for (const q of p.spawns ?? []) todo.push(q); }
    return seen;
  }
  _unthreat(name) {
    const cands = this.select(name).cands;
    for (const m of this.fibers.values()) {
      if (m.phase === "active" || m.error !== null) continue;
      for (const p of this._spawnClosure(m.plugin)) {
        const ex = this.exportsOf(p);
        if (Object.hasOwn(ex, name) && !cands.some((c) => c.prio > ex[name])) return false;
      }
    }
    return true;
  }
  // Guarded:f 的每个导出依赖都受保护(关掉 providersFirst 或不是键卫生时恒真)
  _guarded(f) {
    if (!this.providersFirst || !this.scoped || !f) return true;
    return [...f.plugin.inject, ...(f.plugin.optional ?? [])].every((name) => this._unthreat(name));
  }
  _unguardedActive() {
    for (const f of this.fibers.values()) if (f.phase === "active" && !this._guarded(f)) return true;
    return false;
  }

  // 资源的去向:held 是仍在某个累加器里的获取
  resources() {
    const held = [];
    for (const f of this.fibers.values())
      for (const u of f.acc) if (u.kind === "resource") held.push(u.token);
    return { held: held.sort((a, b) => a - b), released: [...this.released], leaked: this.leaked.map((l) => ({ ...l })) };
  }

  // 观察:一个名字上的贡献。参数可以是完整的键,也可以是名字:导出名按 select 取胜出者,否则取唯一一个这个名字的绑定
  binding(name) {
    if (this.bindings.has(name)) return this.bindings.get(name);
    if (!this.scoped) return undefined;
    const { pid } = this.select(name);
    if (pid !== null) return this.bindings.get(this.byPid.get(pid));
    const hits = [...this.bindings.keys()].filter((k) => k.endsWith(`::${name}`));
    return hits.length === 1 ? this.bindings.get(hits[0]) : undefined;
  }
  // 对外可见的贡献(docs/extensions/PUBLISH.md):贡献者是 Active 的那些;给了 tag 时再加上标记为 tag 的贡献,
  // 所以插件总能看到自己的贡献。加载中、等着重载、卸载中的 fiber 的贡献仍在 b.C 里,但读不到,
  // 于是一个 fiber 的贡献在它提交时一次出现,离开 Active 时一次消失(theories/Ext/Publish.v 的 commit_publishes、leave_hides)。
  // 守卫 when 也只对看得到的贡献求值。
  published(b, tag = null) {
    return b.C.filter((c) => this.fibers.get(c.owner)?.phase === "active" || (tag !== null && c.tag === tag));
  }
  contributions(name, { tag = null } = {}) {
    const b = this.binding(name);
    return b ? this.published(b, tag).map((c) => c.value) : null;
  }
  // 贡献键的推导(见文件中"贡献键"一段):键可以是完整的键或名字(同 binding);tag 是读者(读私有名时要给)
  resolve(key, name, { public: pub = false, tag = null } = {}) {
    const b = this.binding(key);
    return b ? resolveContrib(this.published(b, tag), tag, name, pub) : null;
  }
  chain(key, name, { public: pub = false, tag = null } = {}) {
    const b = this.binding(key);
    return b ? chainContrib(this.published(b, tag), name, pub) : null;
  }
  // 列出全部贡献,不过滤:与演算对拍比的是绑定的状态 bst b
  snapshot() {
    const ser = (v) => JSON.stringify(v, (_, x) => (typeof x === "function" ? "<fn>" : x));
    const keys = [...this.bindings.keys()].sort();
    const out = {};
    for (const k of keys) {
      const b = this.bindings.get(k);
      out[k] = { F: ser(b.F), C: b.C.map((c) => ser(c.value)).sort() };
    }
    const fibers = [...this.fibers.values()]
      .map((f) => `${f.plugin.name}:${f.phase}${f.error ? "!" : ""}`).sort();
    return JSON.stringify({ bindings: out, fibers });
  }
}

module.exports = { I, freerGen, chainFreer, payload, useGate, prim, prims, useClock, Manager, freeze, seal, handle, release, unwrap, withCrash, sourceReq, withSources, staleSource, checkConfig,
  dataFields, dataValid, dataDefaults, dataMigrate, dataRecover,
  checkContribution, resolveContrib, chainContrib, canon };
