"use strict";
// layers.js — 分层的所有者(docs/LAYERS.md,stage L2;演算一侧是 theories/Services/Layer.v)。
//
// 覆盖式的写法是"读旧值、写新值、撤销时写回旧值",两个插件交错撤销就写错(Layer.v 的 layer_vs_store)。
// 这里谁也不直接写目标:插件往目标加一层,目标的实际值由唯一的所有者从当前全部层推导出来,写到真实对象上;
// 撤销只删自己那一层,所有者重新推导。没有人写回旧值,所以逆与状态无关。
//
// 目标由宿主声明(defineTarget),元数据在宿主的端口表(hosts/<宿主>.json 的 ports.<名字>.layer)里,与前端共用:
//   { kind: "value", values?: [...] }   值层:put { set: v, prio? }
//   { kind: "wrap" }                    包装层:put { wrap: (next, ...args) => ..., prio? }
// 宿主给出真实对象的读写:{ get() -> 当前值, set(v) }。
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
//   - 每次增删层后重新推导;值层写真实对象,包装层什么也不写(蹦床在调用时按当时的链走)。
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
  return chainOf(layers).reduceRight((acc, l) => function (...args) { return l.wrap.call(this, acc, ...args); }, base);
}

// ---------------------------------------------------------------- 目标与所有者
const targets = new Map(); // 宿主 -> 名字 -> { kind, values, get, set, shapes }
function defineTarget(host, name, t) {
  if (t.kind !== "value" && t.kind !== "wrap") throw new Error(`target ${host}.${name}: bad kind ${t.kind}`);
  if (typeof t.get !== "function" || typeof t.set !== "function") throw new Error(`target ${host}.${name}: needs get and set`);
  if (!targets.has(host)) targets.set(host, new Map());
  targets.get(host).set(name, { ...t, host, name, shapes: [shapeOf(t.kind)] });
}
// 按端口表登记一个宿主的全部层目标:table 是 hosts/<宿主>.json,impls 给出每个目标的 { get, set }。
// 核对两边列出的目标相同,且端口表里 put 的形状就是这一种层的形状(前端按 put 查形状,运行时按 layer 查)。
function defineTargets(host, table, impls) {
  for (const [name, meta] of Object.entries(table.ports)) {
    if (!meta.layer) continue;
    if (!impls[name]) throw new Error(`${host}: layer target ${name} has no implementation`);
    if (meta.service !== null) throw new Error(`${host}: layer target ${name} must have service null`);
    if (canon(meta.put) !== canon([shapeOf(meta.layer.kind)]))
      throw new Error(`${host}: layer target ${name}: put must be ${canon([shapeOf(meta.layer.kind)])}`);
    defineTarget(host, name, { kind: meta.layer.kind, values: meta.layer.values, ...impls[name] });
  }
  for (const name of Object.keys(impls))
    if (!table.ports[name]?.layer) throw new Error(`${host}: ${name} is not a layer target in the port table`);
}
const targetOf = (host, name) => (host ? targets.get(host)?.get(name) : undefined);
function shapeOf(kind) { return kind === "value" ? { required: ["set"], optional: ["prio"] } : { required: ["wrap"], optional: ["prio"] }; }

const owners = new Map(); // 目标 -> Owner
class Owner {
  constructor(t) {
    this.t = t;
    this.layers = new Set();
    this.installed = false;
    this.base = undefined;
    this.last = undefined;  // 值层:上次写的值;包装层:蹦床
    this.drift = [];        // 漂移的记录:{ at, saw }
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
    if (this.t.kind === "wrap") {
      const owner = this, base = this.base;
      if (typeof base !== "function") throw new Error(`layer ${this.t.name}: base is not a function`);
      const tramp = function (...args) {
        const snap = chainOf([...owner.layers]);
        const self = this;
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
  }
  _sync(at) {
    if (this.layers.size === 0) return this._uninstall(at);
    if (this._drifted(at)) return;
    if (this.t.kind === "value") {
      const { value } = effVal([...this.layers], this.base);
      if (value !== this.last) { this.t.set(value); this.last = value; }
    }
  }
  _uninstall(at) {
    if (!this._drifted(at)) this.t.set(this.base); // 包装层:真实对象仍是蹦床才摘
    this.installed = false;
    this.last = undefined;
  }
  add(layer) {
    if (!this.installed) this._install();
    this.layers.add(layer);
    this._sync("add");
  }
  remove(layer) {
    if (!this.layers.delete(layer)) return;
    layer.live = false;
    this._sync("remove");
  }
  state() {
    const ls = [...this.layers];
    const out = { target: `${this.t.host}.${this.t.name}`, installed: this.installed, layers: chainOf(ls).map((l) => ({ tag: l.tag, prio: l.prio, seq: l.seq })), drift: [...this.drift] };
    if (this.t.kind === "value") {
      const e = effVal(ls, this.base);
      Object.assign(out, { base: this.base, value: e.value, conflict: e.conflict, parties: e.parties });
    }
    return out;
  }
}
const ownerOf = (t) => { if (!owners.has(t)) owners.set(t, new Owner(t)); return owners.get(t); };

// 一次 put:检查形状与值域,登记一层,返回撤销它的函数。被拒时抛错(调用者让 fiber 失败)。
// value 是程序给的 { set, prio? } 或 { wrap, prio? }(包装函数已经 seal 过,卸载后作废;蹦床在作废之前就跳过它)。
function putLayer(t, { tag, seq, value }) {
  if (value === null || typeof value !== "object" || Array.isArray(value)) throw new Error(`layer ${t.name}: put value must be a record`);
  const fields = Object.keys(value);
  const sh = t.shapes[0];
  if (!sh.required.every((f) => fields.includes(f)) || !fields.every((f) => sh.required.includes(f) || sh.optional.includes(f)))
    throw new Error(`layer ${t.name}: fields ${fields.join(",")} do not fit (${sh.required.join(" ")}${sh.optional.map((o) => ` [${o}]`).join("")})`);
  const prio = value.prio ?? 0;
  if (!(Number.isInteger(prio) && prio >= 0)) throw new Error(`layer ${t.name}: prio must be a non-negative integer`);
  const layer = { tag: String(tag), prio, seq, live: true };
  if (t.kind === "value") {
    if (t.values && !t.values.some((v) => canon(v) === canon(value.set)))
      throw new Error(`layer ${t.name}: ${canon(value.set)} is not one of ${t.values.map(canon).join(", ")}`);
    layer.set = value.set;
  } else {
    if (typeof value.wrap !== "function") throw new Error(`layer ${t.name}: wrap is not a function`);
    layer.wrap = value.wrap;
  }
  const owner = ownerOf(t);
  owner.add(layer);
  return () => owner.remove(layer);
}

// 诊断:目标的所有者状态(没有所有者时为 null)
function layerState(host, name) {
  const t = targetOf(host, name);
  const o = t && owners.get(t);
  return o ? o.state() : null;
}

module.exports = { defineTarget, defineTargets, targetOf, putLayer, layerState, effVal, effWrap, chainOf, lcmp, canon };
