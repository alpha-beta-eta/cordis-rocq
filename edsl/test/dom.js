"use strict";
// 用法: node test/dom.js out/racket/examples.js   (或 out/ocaml/examples.js)
// 客户端原语 (runtime/dom.js, edsl/PROTOTYPE.md 10.60) 在 rt.js 上, 页面是这里的假 DOM (只有原语与示例用到的那几样:
// querySelector 认 #id 与标签名, appendChild/removeChild, 属性与文字, window/document 的监听器, 子树上的 childList 记录).
//   - 生成的 badge: 徽标挂上、keydown 显示按键、#log 下的新子节点计数; 卸载即摘下徽标、摘掉监听器、断开监视器;
//   - 页面不满足 (没有 #toolbar、没有 #log): 获取被拒, 加载失败, 先拿到的也撤掉, 什么也不留;
//   - 运行时的参数检查: on* 属性、目标、选项; 没有 document 时获取被拒.

const assert = require("assert");
const path = require("path");
const { I, Manager } = require("../runtime/rt.js");
const examples = require(path.resolve(process.argv[2] ?? "out/racket/examples.js"));

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

// ---- 假 DOM ----
class Target {
  constructor() { this.ls = []; }
  addEventListener(type, fn, o) { this.ls.push({ type, fn, capture: !!(o && o.capture) }); }
  removeEventListener(type, fn, o) {
    const c = !!(o && o.capture);
    this.ls = this.ls.filter((l) => !(l.type === type && l.fn === fn && l.capture === c));
  }
  dispatch(type, ev) { for (const l of [...this.ls]) if (l.type === type) l.fn(ev); }
}
class El extends Target {
  constructor(doc, tag) { super(); this.doc = doc; this.tagName = tag.toUpperCase(); this.attrs = new Map(); this.children = []; this.parentNode = null; this.textContent = ""; }
  setAttribute(k, v) { this.attrs.set(k, String(v)); }
  getAttribute(k) { return this.attrs.has(k) ? this.attrs.get(k) : null; }
  appendChild(c) { c.parentNode = this; this.children.push(c); this.doc.mutated(this, [c]); return c; }
  removeChild(c) { this.children = this.children.filter((x) => x !== c); c.parentNode = null; this.doc.mutated(this, []); return c; }
  *walk() { for (const c of this.children) { yield c; yield* c.walk(); } }
}
function makePage(ids = ["toolbar", "log"]) {
  const doc = new Target();
  const observers = new Set();
  doc.mutated = (target, added) => {
    for (const o of observers)
      for (const { el, init } of o.targets) {
        const inside = el === target || (init.subtree && [...el.walk()].includes(target));
        if (inside && init.childList && added.length) o.cb([{ type: "childList", target, addedNodes: added }]);
      }
  };
  doc.body = new El(doc, "body");
  doc.createElement = (tag) => new El(doc, tag);
  doc.querySelector = (sel) => {
    for (const e of doc.body.walk()) {
      if (sel.startsWith("#") ? e.getAttribute("id") === sel.slice(1) : e.tagName === sel.toUpperCase()) return e;
    }
    return null;
  };
  for (const id of ids) { const e = new El(doc, "div"); e.setAttribute("id", id); doc.body.children.push(e); e.parentNode = doc.body; }
  class MO {
    constructor(cb) { this.cb = cb; this.targets = []; }
    observe(el, init) { this.targets.push({ el, init }); observers.add(this); }
    disconnect() { observers.delete(this); this.targets = []; }
  }
  const win = new Target();
  globalThis.document = doc; globalThis.window = win; globalThis.MutationObserver = MO;
  return { doc, win, observers };
}
function noPage() { delete globalThis.document; delete globalThis.window; delete globalThis.MutationObserver; }

function run(plugin) {
  const m = new Manager();
  const id = m.install(plugin);
  m.settle();
  return { m, id };
}
const badgeOf = (doc) => doc.querySelector("#toolbar").children.find((c) => c.getAttribute("class") === "edsl-badge");

check("生成的 badge: 徽标挂上; keydown 显示按键; #log 下的新子节点计数", () => {
  const { doc, win } = makePage();
  const { m, id } = run(examples.badge);
  assert.strictEqual(m.failure(id), null);
  const b = badgeOf(doc);
  assert.ok(b, "徽标挂在 #toolbar 下");
  assert.strictEqual(b.tagName, "SPAN");
  assert.strictEqual(b.textContent, "-");
  win.dispatch("keydown", { key: "k" });
  assert.strictEqual(b.textContent, "k");
  const log = doc.querySelector("#log");
  const row = log.appendChild(doc.createElement("p"));
  row.appendChild(doc.createElement("span")); // subtree
  assert.strictEqual(b.getAttribute("data-count"), "2");
  assert.deepStrictEqual(win.ls.map((l) => l.type), ["keydown"]);
});

check("卸载: 徽标摘下、监听器摘掉、监视器断开, 之后的事件什么也不做", () => {
  const { doc, win, observers } = makePage();
  const { m, id } = run(examples.badge);
  const b = badgeOf(doc);
  m.dispose(id);
  m.settle();
  assert.strictEqual(badgeOf(doc), undefined);
  assert.strictEqual(b.parentNode, null);
  assert.deepStrictEqual(win.ls, []);
  assert.strictEqual(observers.size, 0);
  win.dispatch("keydown", { key: "x" });
  doc.querySelector("#log").appendChild(doc.createElement("p"));
  assert.strictEqual(b.textContent, "-");
  assert.deepStrictEqual(m.resources().held, []);
});

check("页面不满足: 没有 #log 时获取被拒, 加载失败, 已挂的徽标与监听器也撤掉", () => {
  const { doc, win, observers } = makePage(["toolbar"]);
  const { m, id } = run(examples.badge);
  assert.ok(m.failure(id), "加载失败");
  assert.match(m.failure(id).why, /no element matches #log/);
  assert.strictEqual(badgeOf(doc), undefined);
  assert.deepStrictEqual(win.ls, []);
  assert.strictEqual(observers.size, 0);
  assert.deepStrictEqual(m.resources().held, []);
  // 没有 #toolbar: 第一项就被拒
  const p2 = makePage(["log"]);
  const r2 = run(examples.badge);
  assert.match(r2.m.failure(r2.id).why, /no element matches #toolbar/);
  assert.deepStrictEqual(p2.win.ls, []);
});

check("运行时的参数检查: on* 属性、目标、未知选项、非布尔选项、标签; 没有 document 时获取被拒", () => {
  const bad = (args) => {
    const plugin = { name: "bad", inject: [], optional: [], provide: [], exports: {}, *body() { yield I.resource(require("../runtime/rt.js").prim(args[0]), args.slice(1)); } };
    const { m, id } = run(plugin);
    return m.failure(id)?.why ?? null;
  };
  const f = () => {};
  makePage();
  assert.match(bad(["dom-node", "#toolbar", "a", { attrs: { onclick: "x()" } }]), /inline handler/);
  assert.match(bad(["dom-node", "#toolbar", "a", { attrs: { href: 1 } }]), /must be a string/);
  assert.match(bad(["dom-node", "#toolbar", "<script>"]), /bad tag/);
  assert.match(bad(["dom-listen", "#toolbar", "click", f]), /target must be/);
  assert.match(bad(["dom-listen", "window", "click", f, { once: true }]), /unknown option once/);
  assert.match(bad(["dom-watch", "#log", f, { subtree: "yes" }]), /subtree must be a boolean/);
  assert.match(bad(["dom-watch", "#log", f, { subtree: true }]), /one of childList/);
  noPage();
  assert.match(bad(["dom-node", "#toolbar", "span"]), /no document/);
});

noPage();
console.log(`dom (${path.basename(path.dirname(process.argv[2] ?? "out/racket/x"))}): ${checks} checks passed`);
