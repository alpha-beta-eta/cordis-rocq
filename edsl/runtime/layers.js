"use strict";
// layers.js — 分层的所有者(docs/extensions/LAYERS.md,stage L2;演算一侧是 theories/Services/Layer.v)。
//
// 覆盖式的写法是"读旧值、写新值、撤销时写回旧值",两个插件交错撤销就写错(Layer.v 的 layer_vs_store)。
// 这里谁也不直接写目标:插件往目标加一层,目标的实际值由唯一的所有者从当前全部层推导出来,写到真实对象上;
// 撤销只删自己那一层,所有者重新推导。没有人写回旧值,所以逆与状态无关。
//
// 目标由宿主声明(defineTarget),元数据在宿主的端口表(hosts/<宿主>.json 的 ports.<名字>.layer)里,与前端共用:
//   { kind: "value", values?: [...] }   值层:put { set: v, prio? }
//   { kind: "wrap" }                    包装层:put { wrap: (next, ...args) => ..., prio? }
//   { kind: "combine" }                 组合层(2.3):put 取五种角色之一,{ observe | args | claim+run | result | around, prio? }
//   { kind: "object", methods: [...] }  对象目标(2.5):put { methods: { 成员名: 那个成员的一层(不带 prio) }, prio? },原子地落到这些成员上
// 宿主给出真实对象的读写:{ get() -> 当前值, set(v) };端口表写 external: "base" 的目标还要给出 intercept(LAYERS.md 3.1)。
//
// 推导(与 Layer.v 一一对应,都只取决于存活层的集合,与谁先装无关,eff_perm):
//   - 全序:优先级高者在前,再按标记(贡献者 fiber 的作用域)、再按 seq(这一层是该 fiber 本次加载里对这个目标的
//     第几个 put)。程序是确定的,所以全序与调度无关;包装函数不可比较,靠的正是 seq(LAYERS.md 2.2)。
//   - 值层 eff_val:取优先级最高的那些层,值按规范序列化去重,恰好一个值即它,否则(没有层,或冲突)是 base;
//     冲突时 parties 按全序列出各方(eff_val_conflict)。两层要同一个值不算冲突(eff_val_agree)。
//   - 包装层 eff_wrap:按全序从外到内包住 base。
//
// 所有者(LAYERS.md 第 3 节,不在演算里,是服务的实现):
//   - 第一层到来时装上:记下 base(真实对象此刻的值);包装层装上蹦床。
//   - 每次增删层后重新推导;值层写真实对象,包装层什么也不写(蹦床在调用时按当时的链走)。推导是增量的:值层维护
//     按优先级分格、按值计重数的索引(ValIndex),增删一层只动一格;包装层与组合层缓存排好的链,增删层时作废。
//     effVal、effWrap、effComb 仍是纯的参照,测试逐步核对两边相同。
//   - 写之前先核对真实对象仍是自己上次写的值(或仍是自己的蹦床);不是,就是有外人写过:记下漂移,不覆盖外人的值。
//   - 最后一层撤掉时写回 base(单写者写回 base 是安全的,有漂移时同样不写);蹦床只在真实对象仍是它时摘掉。
//   - 不变式(没有漂移时):任何时刻真实对象等于当前存活层的 eff。stage L3 用对拍检查它。
// 蹦床:一次调用在进入时取链的快照,沿快照往里调;途中到达一个已经撤掉的层就跳过它,调下一层,所以撤掉一层不会
// 打断别人正在进行的调用,也不会让 base 调不到。
//
// 值不在 values 里、形状不对、包装不是函数,都是这次 put 被拒(获取失败,LAYERS.md 9.2),不是冲突。
// 目标属于进程,所有者在进程里只有一个:rt.js 的各个 Manager 与 Cordis 适配层共用这里的表。

// 规范序列化(与 rt.js 的 canon 相同;这里不 require rt.js,避免循环)
function canon(x) {
  if (typeof x === "function") return '"<fn>"';
  if (x === null || typeof x !== "object") return JSON.stringify(x) ?? "null";
  if (Array.isArray(x)) return `[${x.map(canon).join(",")}]`;
  return `{${Object.keys(x).sort().map((k) => `${JSON.stringify(k)}:${canon(x[k])}`).join(",")}}`;
}

// ---------------------------------------------------------------- 推导(纯函数,对拍用)
// 层:{ tag: 字符串, prio: 非负整数, seq: 非负整数, set?: 值, wrap?: 函数 }
const lcmp = (a, b) => b.prio - a.prio || (a.tag < b.tag ? -1 : a.tag > b.tag ? 1 : 0) || a.seq - b.seq;
function chainOf(layers) { return [...layers].sort(lcmp); }

// 相对声明(LAYERS.md 2.6,Layer.v 的 cchain):一层可以写 outside: [标记...],要求排在这些标记的层之外。只在不同标记的
// 层之间起作用;同一插件的几层照旧按 seq。链从里往外搭:每一步在剩下的层里,取没有被要求排在别的剩下的层之外的那些层中
// 全序最大的放到最里面;全都被挡住(成环)时取剩下的最大者,记下打破的环。这样只有声明的层往外挪,没有声明的层之间保持
// 原来的次序;结果只取决于存活层的集合。
const before = (a, b) => a.tag !== b.tag && (a.outside ?? []).includes(b.tag);
function orderOf(layers) {
  const rest = chainOf(layers);
  const inner = [], broken = [];
  while (rest.length) {
    let i = rest.length - 1;
    while (i >= 0 && rest.some((e2) => before(rest[i], e2))) i--;
    if (i < 0) { i = rest.length - 1; broken.push(rest[i]); }
    inner.push(rest.splice(i, 1)[0]);
  }
  return { order: inner.reverse(), broken };
}
function topOf(layers) {
  if (layers.length === 0) return [];
  const m = Math.max(...layers.map((l) => l.prio));
  return layers.filter((l) => l.prio === m);
}
// 值层:{ value, conflict, parties }
function effVal(layers, base) {
  const top = topOf(layers);
  const vals = new Map();
  for (const l of top) if (!vals.has(canon(l.set))) vals.set(canon(l.set), l.set);
  if (vals.size === 1) return { value: [...vals.values()][0], conflict: false, parties: [] };
  if (vals.size === 0) return { value: base, conflict: false, parties: [] };
  return { value: base, conflict: true, parties: chainOf(top).map((l) => ({ tag: l.tag, prio: l.prio, seq: l.seq, set: l.set })) };
}
// 包装层:链从外到内包住 base(只用于对拍与诊断;真实对象上走蹦床)
function effWrap(layers, base) {
  return orderOf(layers).order.reduceRight((acc, l) => function (...args) { return l.wrap.call(this, acc, ...args); }, base);
}

// 组合层(LAYERS.md 2.3,Layer.v 的 eff_comb):层拿不到 next,只能取五种角色之一,组合由所有者控制。
//   observe(...a)         观察:看到变换后的参数,返回值与异常都丢弃(异常记入诊断)
//   args(...a) -> 数组    改参数:按链的次序从外到内依次作用
//   claim(...a) -> 真假,run(...a)   认领:认领者中取优先级最高的,恰好一个就由它的 run 代替 base;多于一个是冲突,调 base 并记入诊断
//   result(r, ...a) -> r  改结果:从内到外依次作用;r 是 thenable 时在它完成之后作用
//   around(go, ...a)      环绕观察:看到原始参数,同步调用 go() 恰好一次;所有者返回 go 的结果或抛出它的异常,
//                         around 的返回值与异常都丢弃;没调 go 时所有者补调并记入诊断
// snap 是按全序排好的层(调用开始时的快照);途中撤掉的层(live 为假)跳过。diag 是诊断记录(数组,可省)。
const ROLES = ["observe", "args", "claim", "result", "around"];
const isThenable = (r) => r !== null && (typeof r === "object" || typeof r === "function") && typeof r.then === "function";
const who = (l) => ({ tag: l.tag, prio: l.prio, seq: l.seq });
function combine(snap, base, self, args, diag) {
  const note = (d) => { if (diag) { diag.push(d); if (diag.length > 100) diag.shift(); } };
  const core = () => {
    let a = args;
    for (const l of snap) {
      if (l.role !== "args" || !l.live) continue;
      const n = l.args.apply(self, a);
      if (!Array.isArray(n)) throw new TypeError(`layer ${l.tag}#${l.seq}: args must return an array`);
      a = n;
    }
    for (const l of snap) {
      if (l.role !== "observe" || !l.live) continue;
      try { l.observe.apply(self, a); } catch (e) { note({ kind: "observe-threw", ...who(l), error: String(e) }); }
    }
    const claimers = snap.filter((l) => l.role === "claim" && l.live && l.claim.apply(self, a) === true);
    const top = topOf(claimers);
    let r;
    if (top.length === 1) r = top[0].run.apply(self, a);
    else {
      if (top.length > 1) note({ kind: "claim-conflict", parties: chainOf(top).map(who) });
      r = base.apply(self, a);
    }
    const res = snap.filter((l) => l.role === "result");
    for (let i = res.length - 1; i >= 0; i--) {
      const l = res[i];
      if (!l.live) continue;
      r = isThenable(r) ? r.then((v) => (l.live ? l.result.call(self, v, ...a) : v)) : l.result.call(self, r, ...a);
    }
    return r;
  };
  const arounds = snap.filter((l) => l.role === "around");
  const run = (i) => {
    if (i === arounds.length) return core();
    const l = arounds[i];
    if (!l.live) return run(i + 1);
    let called = false, out;
    const go = () => {
      if (called) throw new Error(`layer ${l.tag}#${l.seq}: go called twice`);
      called = true;
      try { out = { ok: true, v: run(i + 1) }; } catch (e) { out = { ok: false, e }; }
      if (out.ok) return out.v;
      throw out.e;
    };
    try { l.around.call(self, go, ...args); } catch (e) {
      if (!(out && !out.ok && e === out.e)) note({ kind: "around-threw", ...who(l), error: String(e) });
    }
    if (!called) { note({ kind: "around-missed-go", ...who(l) }); try { go(); } catch (_) { /* 结果在 out 里 */ } }
    if (out.ok) return out.v;
    throw out.e;
  };
  return run(0);
}
// 并列(Layer.v 的 wparties、cparties):链上与另一个标记的层同优先级的层,按链的次序。它们之间的次序由标记决定,
// 没有人选过,所以作为诊断报告。包装目标看整条链;组合目标只看次序有影响的两组角色(改参数、改结果),各自在组内看,
// 认领者同优先级本来就是冲突。目标在端口表里声明 commute: true(层两两可交换,次序无所谓)时不报告。
function ties(ls) {
  return ls.filter((l) => ls.some((m) => m.prio === l.prio && m.tag !== l.tag));
}
function tiesOf(kind, layers) {
  const c = chainOf(layers);
  if (kind === "wrap") return ties(c);
  return [...ties(c.filter((l) => l.role === "args")), ...ties(c.filter((l) => l.role === "result"))];
}

// 接口检查(借 mixin 的定义域):目标在端口表里声明 sig(例如 { arity: 1 }),一层可以在 put 时带上它要求的 sig,
// 每个字段都要与目标的相同,否则这次 put 被拒。目标没有声明 sig 时,带 sig 的层也被拒:无从核对。
function checkSig(t, sig) {
  if (sig === null || typeof sig !== "object" || Array.isArray(sig)) throw new Error(`layer ${t.name}: sig must be a record`);
  if (!t.sig) throw new Error(`layer ${t.name}: the target declares no sig`);
  for (const [k, v] of Object.entries(sig))
    if (canon(v) !== canon(t.sig[k])) throw new Error(`layer ${t.name}: sig.${k} is ${canon(v)}, the target has ${canon(t.sig[k])}`);
}

// 组合层的实际函数(只用于对拍与诊断;真实对象上走蹦床)
function effComb(layers, base, diag) {
  const snap = orderOf(layers).order;
  return function (...args) { return combine(snap, base, this, args, diag); };
}

// ---------------------------------------------------------------- 目标与所有者
const targets = new Map(); // 宿主 -> 名字 -> { kind, values, get, set, shapes }
function defineTarget(host, name, t) {
  if (!["value", "wrap", "combine", "object"].includes(t.kind)) throw new Error(`target ${host}.${name}: bad kind ${t.kind}`);
  if (t.kind === "object") {
    // 对象目标(LAYERS.md 2.5):几个已声明的目标(通常是同一个对象上的几个方法)组成一组,一次 put 原子地落到其中若干个上
    if (!Array.isArray(t.methods) || t.methods.length === 0) throw new Error(`target ${host}.${name}: an object target needs methods`);
    for (const m of t.methods) {
      const mt = targets.get(host)?.get(m);
      if (!mt || mt.kind === "object") throw new Error(`target ${host}.${name}: method ${m} is not a declared value, wrap or combine target`);
    }
  } else if (typeof t.get !== "function" || typeof t.set !== "function") throw new Error(`target ${host}.${name}: needs get and set`);
  // 外部写入的策略(LAYERS.md 3.1):缺省是漂移(外部写入胜过层,所有者停手);"base" 要宿主给出 intercept(onWrite) -> 恢复函数,
  // 它把目标的写入口换成 onWrite,宿主的 set 绕过它直接写
  if (t.external !== undefined && t.external !== "base") throw new Error(`target ${host}.${name}: external must be "base" or absent`);
  if (t.external === "base" && (t.kind === "object" || typeof t.intercept !== "function"))
    throw new Error(`target ${host}.${name}: external "base" needs an intercept`);
  if (!targets.has(host)) targets.set(host, new Map());
  targets.get(host).set(name, { ...t, host, name, shapes: shapesOf(t.kind) });
}
// 按端口表登记一个宿主的全部层目标:table 是 hosts/<宿主>.json,impls 给出每个目标的 { get, set }。
// 核对两边列出的目标相同,且端口表里 put 的形状就是这一种层的形状(前端按 put 查形状,运行时按 layer 查)。
function defineTargets(host, table, impls) {
  // 对象目标引用别的目标,放在最后登记
  const entries = Object.entries(table.ports).filter(([, m]) => m.layer)
    .sort(([, a], [, b]) => (a.layer.kind === "object") - (b.layer.kind === "object"));
  for (const [name, meta] of entries) {
    if (meta.layer.kind === "object") {
      if (meta.service !== null) throw new Error(`${host}: layer target ${name} must have service null`);
      if (canon(meta.put) !== canon(shapesOf("object"))) throw new Error(`${host}: layer target ${name}: put must be ${canon(shapesOf("object"))}`);
      defineTarget(host, name, { kind: "object", methods: meta.layer.methods });
      continue;
    }
    if (!impls[name]) throw new Error(`${host}: layer target ${name} has no implementation`);
    if (meta.service !== null) throw new Error(`${host}: layer target ${name} must have service null`);
    if (canon(meta.put) !== canon(shapesOf(meta.layer.kind)))
      throw new Error(`${host}: layer target ${name}: put must be ${canon(shapesOf(meta.layer.kind))}`);
    defineTarget(host, name, { kind: meta.layer.kind, values: meta.layer.values, sig: meta.layer.sig, commute: meta.layer.commute, external: meta.layer.external, ...impls[name] });
  }
  for (const name of Object.keys(impls))
    if (!table.ports[name]?.layer || table.ports[name].layer.kind === "object")
      throw new Error(`${host}: ${name} is not a value, wrap or combine target in the port table`);
}
const targetOf = (host, name) => (host ? targets.get(host)?.get(name) : undefined);
// put 的形状:值层一种,包装层一种,组合层每个角色一种(认领要 claim 与 run 两个函数)
// 包装层与组合层的一层还可以带 sig:它对目标接口的要求(研究报告 layers-advice.md 课题 A,借 mixin 的定义域检查)
function shapesOf(kind) {
  const sh = (...required) => ({ required, optional: kind === "value" ? ["prio"] : ["prio", "sig", "outside"] });
  if (kind === "value") return [sh("set")];
  if (kind === "wrap") return [sh("wrap")];
  if (kind === "object") return [{ required: ["methods"], optional: ["prio"] }];
  return [sh("observe"), sh("args"), sh("claim", "run"), sh("result"), sh("around")];
}

// 值层的增量推导(docs/research/retractable-folds.md 课题 1):eff_val 是"取最高优先级、按值去重"的折叠,维护
// 优先级 -> (规范序列化 -> 要这个值的层,按加入的次序) 两级映射与当前最高优先级,增删一层只动它那一格,不扫全部层。
// 实际值:最高那一格里恰好一个值就是它(代表取那一格里最早加入的层的 set,与 effVal 在 [...layers] 上取的相同),
// 没有层或多于一个值就是 base。冲突各方只在 state() 时从最高那一格按全序排出来。结果与 effVal 逐项相同(测试核对)。
class ValIndex {
  constructor() {
    this.buckets = new Map(); // prio -> Map(canon -> Set(层))
    this.key = new Map();     // 层 -> canon(加入时算好,值以后被改也按加入时的删)
    this.max = -1;            // 当前最高优先级;没有层时为 -1(优先级是非负整数)
  }
  add(l) {
    const k = canon(l.set);
    this.key.set(l, k);
    let b = this.buckets.get(l.prio);
    if (!b) this.buckets.set(l.prio, (b = new Map()));
    let s = b.get(k);
    if (!s) b.set(k, (s = new Set()));
    s.add(l);
    if (l.prio > this.max) this.max = l.prio;
  }
  remove(l) {
    const k = this.key.get(l);
    this.key.delete(l);
    const b = this.buckets.get(l.prio), s = b.get(k);
    s.delete(l);
    if (s.size > 0) return;
    b.delete(k);
    if (b.size > 0) return;
    this.buckets.delete(l.prio);
    // 最高那一格空了:在剩下的优先级里重新取最大(不同优先级的个数,通常很少)
    if (l.prio === this.max) { this.max = -1; for (const p of this.buckets.keys()) if (p > this.max) this.max = p; }
  }
  eff(base) {
    const b = this.buckets.get(this.max);
    if (!b) return { value: base, conflict: false };
    if (b.size === 1) return { value: b.values().next().value.values().next().value.set, conflict: false };
    return { value: base, conflict: true };
  }
  parties() {
    const b = this.buckets.get(this.max);
    if (!b || b.size < 2) return [];
    const top = [];
    for (const s of b.values()) for (const l of s) top.push(l);
    return chainOf(top).map((l) => ({ tag: l.tag, prio: l.prio, seq: l.seq, set: l.set }));
  }
}

const owners = new Map(); // 目标 -> Owner
class Owner {
  constructor(t) {
    this.t = t;
    this.layers = new Set();
    this.val = t.kind === "value" ? new ValIndex() : null;
    this.ord = null;        // 排好的链的缓存({ order, broken }),增删层时作废(AMOP 的"整体重算加缓存")
    this.installed = false;
    this.base = undefined;
    this.last = undefined;  // 值层:上次写的值;包装层:蹦床
    this.drift = [];        // 漂移的记录:{ at, saw }
    this.diag = [];         // 组合层的诊断:认领冲突、观察者抛错、环绕观察漏调 go(最近 100 条)
    this.external = [];     // 被拦下的外部写入(外部写入成为 base 的策略):{ saw }
    this.unintercept = null;
  }
  _drifted(at) {
    const saw = this.t.get();
    if (saw === this.last) return false;
    this.drift.push({ at, saw: typeof saw === "function" ? "<fn>" : saw });
    return true;
  }
  _install() {
    this.base = this.t.get();
    this.installed = true;
    if (this.t.kind === "wrap" || this.t.kind === "combine") {
      const owner = this;
      if (typeof this.base !== "function") throw new Error(`layer ${this.t.name}: base is not a function`);
      // base 在调用时读:外部写入成为 base 的策略下,base 会换(像 Emacs 重新定义函数时保留 advice、只换最内层)
      // 快照是缓存的链:增删层时换一个新数组,旧数组不再改动,进行中的调用拿着的快照照旧
      const tramp = this.t.kind === "combine"
        ? function (...args) { return combine(owner._order().order, owner.base, this, args, owner.diag); }
        : function (...args) {
          const snap = owner._order().order;
          const self = this, base = owner.base;
          const call = (i, a) => {
            let j = i;
            while (j < snap.length && !snap[j].live) j++; // 途中撤掉的层跳过
            if (j === snap.length) return base.apply(self, a);
            return snap[j].wrap.call(self, (...b) => call(j + 1, b), ...a);
          };
          return call(0, args);
        };
      this.t.set(tramp);
      this.last = tramp;
    } else {
      this.last = this.base;
    }
    // 外部写入成为 base(LAYERS.md 3.1):把目标的写入口换成所有者的,外部写入只换 base,实际值照旧由层推导
    if (this.t.external === "base") this.unintercept = this.t.intercept((v) => this._externalWrite(v));
  }
  _externalWrite(v) {
    if (this.t.kind !== "value" && typeof v !== "function") throw new TypeError(`layer ${this.t.name}: the base must be a function`);
    this.base = v;
    this.external.push({ saw: typeof v === "function" ? "<fn>" : v });
    if (this.external.length > 100) this.external.shift();
    if (this.t.kind === "value" && !this._drifted("external")) {
      const { value } = this.val.eff(this.base);
      if (value !== this.last) { this.t.set(value); this.last = value; }
    }
  }
  // 排好的链:值层按全序(只供 state),包装层与组合层按相对声明(orderOf);没作废就用缓存
  _order() {
    if (this.ord === null) {
      const ls = [...this.layers];
      this.ord = this.t.kind === "value" ? { order: chainOf(ls), broken: [] } : orderOf(ls);
    }
    return this.ord;
  }
  _sync(at) {
    if (this.layers.size === 0) return this._uninstall(at);
    if (this._drifted(at)) return;
    if (this.t.kind === "value") {
      const { value } = this.val.eff(this.base);
      if (value !== this.last) { this.t.set(value); this.last = value; }
    }
  }
  _uninstall(at) {
    if (!this._drifted(at)) this.t.set(this.base); // 包装层:真实对象仍是蹦床才摘
    if (this.unintercept) { this.unintercept(); this.unintercept = null; }
    this.installed = false;
    this.last = undefined;
  }
  add(layer) {
    if (!this.installed) this._install();
    if (this.layers.has(layer)) return;
    this.layers.add(layer);
    if (this.val) this.val.add(layer);
    this.ord = null;
    this._sync("add");
  }
  remove(layer) {
    if (!this.layers.delete(layer)) return;
    layer.live = false;
    if (this.val) this.val.remove(layer);
    this.ord = null;
    this._sync("remove");
  }
  state() {
    const ls = [...this.layers];
    const ord = this._order();
    const out = { target: `${this.t.host}.${this.t.name}`, installed: this.installed, layers: ord.order.map((l) => ({ tag: l.tag, prio: l.prio, seq: l.seq, ...(l.role ? { role: l.role } : {}) })), drift: [...this.drift], external: [...this.external] };
    if (this.t.kind === "combine") out.diag = [...this.diag];
    if (this.t.kind !== "value") out.ties = this.t.commute ? [] : tiesOf(this.t.kind, ls).map(who);
    if (this.t.kind !== "value") out.cycle = ord.broken.map(who); // 打破环时取出的层(没有环时为空)
    if (this.t.kind === "value") {
      const e = this.val.eff(this.base);
      Object.assign(out, { base: this.base, value: e.value, conflict: e.conflict, parties: this.val.parties() });
    }
    return out;
  }
}
const ownerOf = (t) => { if (!owners.has(t)) owners.set(t, new Owner(t)); return owners.get(t); };

// 一层的检查:形状、优先级、值域、sig、角色。不登记,只返回这一层(不带 tag 与 seq)。被拒时抛错。
// objPrio 给出时(对象目标的成员),值里不能再写 prio:成员的优先级是整个对象的。
function prepare(t, value, objPrio) {
  if (value === null || typeof value !== "object" || Array.isArray(value)) throw new Error(`layer ${t.name}: put value must be a record`);
  if (objPrio !== undefined && "prio" in value) throw new Error(`layer ${t.name}: a member of an object put takes the object's prio`);
  const fields = Object.keys(value);
  const fits = (sh) => sh.required.every((f) => fields.includes(f)) && fields.every((f) => sh.required.includes(f) || sh.optional.includes(f));
  const sh = t.shapes.find(fits);
  if (!sh)
    throw new Error(`layer ${t.name}: fields ${fields.join(",")} do not fit ${t.shapes.map((s) => `(${s.required.join(" ")}${s.optional.map((o) => ` [${o}]`).join("")})`).join(" or ")}`);
  const prio = objPrio ?? value.prio ?? 0;
  if (!(Number.isInteger(prio) && prio >= 0)) throw new Error(`layer ${t.name}: prio must be a non-negative integer`);
  if (value.sig !== undefined) checkSig(t, value.sig);
  const layer = { prio, live: true };
  for (const f of ["outside"]) {
    if (value[f] === undefined) continue;
    if (!Array.isArray(value[f]) || !value[f].every((x) => typeof x === "string"))
      throw new Error(`layer ${t.name}: ${f} must be a list of tags`);
    layer[f] = [...value[f]];
  }
  if (t.kind === "value") {
    if (t.values && !t.values.some((v) => canon(v) === canon(value.set)))
      throw new Error(`layer ${t.name}: ${canon(value.set)} is not one of ${t.values.map(canon).join(", ")}`);
    layer.set = value.set;
  } else if (t.kind === "wrap") {
    if (typeof value.wrap !== "function") throw new Error(`layer ${t.name}: wrap is not a function`);
    layer.wrap = value.wrap;
  } else {
    layer.role = sh.required[0];
    for (const f of sh.required) {
      if (typeof value[f] !== "function") throw new Error(`layer ${t.name}: ${f} is not a function`);
      layer[f] = value[f];
    }
  }
  return layer;
}

// 一次 put:检查,登记,返回撤销它的函数。被拒时抛错(调用者让 fiber 失败),什么也没登记。
// value 是程序给的一层(函数已经 seal 过,卸载后作废;蹦床在作废之前就跳过它)。
// seq 是数,或者按目标名给出 seq 的函数:对象目标的一次 put 落到几个成员上,每个成员的 seq 与本 fiber 对这个成员的
// 直接 put 一起数,否则同一插件在一个成员上的两层会在全序里打平。返回的撤销函数带 layers:登记了哪些层(只供观察)。
function putLayer(t, { tag, seq, value }) {
  const seqOf = (name) => (typeof seq === "function" ? seq(name) : seq);
  let parts;
  if (t.kind === "object") {
    if (value === null || typeof value !== "object" || Array.isArray(value)) throw new Error(`layer ${t.name}: put value must be a record`);
    const fields = Object.keys(value);
    if (!fields.includes("methods") || !fields.every((f) => f === "methods" || f === "prio"))
      throw new Error(`layer ${t.name}: fields ${fields.join(",")} do not fit (methods [prio])`);
    const prio = value.prio ?? 0;
    if (!(Number.isInteger(prio) && prio >= 0)) throw new Error(`layer ${t.name}: prio must be a non-negative integer`);
    const ms = value.methods;
    if (ms === null || typeof ms !== "object" || Array.isArray(ms) || Object.keys(ms).length === 0)
      throw new Error(`layer ${t.name}: methods must be a non-empty record`);
    // 先检查全部成员,再登记:一个成员被拒,整个 put 被拒,哪个成员上都没有这一层(原子)
    parts = Object.keys(ms).sort().map((name) => {
      if (!t.methods.includes(name)) throw new Error(`layer ${t.name}: ${name} is not one of its methods (${t.methods.join(", ")})`);
      const mt = targetOf(t.host, name);
      return { t: mt, layer: prepare(mt, ms[name], prio) };
    });
  } else {
    parts = [{ t, layer: prepare(t, value) }];
  }
  for (const p of parts) Object.assign(p.layer, { tag: String(tag), seq: seqOf(p.t.name) });
  for (const p of parts) ownerOf(p.t).add(p.layer);
  const undo = () => { for (const p of parts) ownerOf(p.t).remove(p.layer); };
  undo.layers = parts.map((p) => ({ target: p.t.name, seq: p.layer.seq, prio: p.layer.prio, layer: p.layer }));
  return undo;
}

// 诊断:目标的所有者状态(没有所有者时为 null)
// 对象目标没有自己的所有者:给出各成员的状态
function layerState(host, name) {
  const t = targetOf(host, name);
  if (t?.kind === "object") return { target: `${host}.${name}`, kind: "object", methods: Object.fromEntries(t.methods.map((m) => [m, layerState(host, m)])) };
  const o = t && owners.get(t);
  return o ? o.state() : null;
}

module.exports = { defineTarget, defineTargets, targetOf, putLayer, layerState, effVal, effWrap, effComb, combine, ROLES, tiesOf, orderOf, chainOf, lcmp, canon };
