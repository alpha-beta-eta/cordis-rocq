"use strict";
// 客户端原语 (edsl/PROTOTYPE.md 10.60): 页面上的节点、全局监听器与 DOM 监视器, 各是撤销栈上的一项, 随所在 fiber 撤销.
// 本文件不依赖 Node: 只在获取时读 globalThis.document / window / MutationObserver, 浏览器里打包也能用; rt.js 的
// prims 指向这里. 获取时页面不满足 (没有 document、选择器找不到元素) 即获取被拒, 所在 fiber 加载失败, 不留东西.
//
//   dom-node   (n <- resource dom-node 父选择器 标签 [opts])
//              获取 = document.createElement(标签), 设好属性与文字, 挂到 querySelector(父选择器) 的末尾; 释放 = 从父节点摘下.
//              opts: attrs (record, 值是字符串; 不收 on* 属性: 行内脚本不归程序, 行为经载荷挂在句柄上), text (字符串).
//              句柄是元素本身 (宿主的对象, 不冻结), 交给载荷.
//   dom-listen (resource dom-listen 目标 事件 处理器 [opts])
//              目标只能是 "window" 或 "document" (元素上的监听由载荷经节点句柄挂, 随节点摘下而去); 释放 = removeEventListener.
//              opts: capture、passive (布尔). 释放先作废再摘, 宿主已排进队列的事件在释放之后不交给处理器 (与计时器相同).
//   dom-watch  (resource dom-watch 选择器 处理器 [opts])
//              获取 = new MutationObserver(处理器).observe(querySelector(选择器), opts); 释放 = disconnect.
//              opts: childList、attributes、characterData、subtree (布尔), 默认 { childList: true }; 前三个至少一个为真.
//              处理器收到变动记录的数组 (宿主的对象).

const TAG = /^[A-Za-z][A-Za-z0-9-]*$/;

function page(who) {
  const doc = globalThis.document;
  if (!doc || typeof doc.querySelector !== "function") throw new Error(`${who}: no document`);
  return doc;
}
function opts(who, o, fields) {
  if (o === undefined) return {};
  if (o === null || typeof o !== "object" || Array.isArray(o)) throw new Error(`${who}: options must be a record`);
  for (const k of Object.keys(o)) if (!fields.includes(k)) throw new Error(`${who}: unknown option ${k}`);
  return o;
}
function bools(who, o, names) {
  for (const k of names) if (o[k] !== undefined && typeof o[k] !== "boolean") throw new Error(`${who}: ${k} must be a boolean`);
}
function find(who, doc, sel) {
  if (typeof sel !== "string" || sel === "") throw new Error(`${who}: bad selector ${JSON.stringify(sel)}`);
  const el = doc.querySelector(sel);
  if (!el) throw new Error(`${who}: no element matches ${sel}`);
  return el;
}

const nodes = new WeakMap(); // 元素 -> { live }
function nodeOwned(parent, tag, o) {
  const doc = page("dom-node");
  if (typeof tag !== "string" || !TAG.test(tag)) throw new Error(`dom-node: bad tag ${JSON.stringify(tag)}`);
  o = opts("dom-node", o, ["attrs", "text"]);
  const attrs = o.attrs ?? {};
  if (attrs === null || typeof attrs !== "object" || Array.isArray(attrs)) throw new Error("dom-node: attrs must be a record");
  for (const [k, v] of Object.entries(attrs)) {
    if (/^on/i.test(k)) throw new Error(`dom-node: attribute ${k} is an inline handler; attach behaviour through a payload`);
    if (typeof v !== "string") throw new Error(`dom-node: attribute ${k} must be a string`);
  }
  if (o.text !== undefined && typeof o.text !== "string") throw new Error("dom-node: text must be a string");
  const host = find("dom-node", doc, parent);
  const el = doc.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, v);
  if (o.text !== undefined) el.textContent = o.text;
  host.appendChild(el);
  nodes.set(el, { live: true });
  return el;
}
function removeNode(el) {
  const st = nodes.get(el);
  if (!st || !st.live) return;
  st.live = false;
  if (el.parentNode) el.parentNode.removeChild(el);
}

const listeners = new WeakMap();
function listenOwned(target, event, handler, o) {
  page("dom-listen");
  if (target !== "window" && target !== "document") throw new Error(`dom-listen: target must be "window" or "document", got ${JSON.stringify(target)}`);
  if (typeof event !== "string" || event === "") throw new Error("dom-listen: bad event name");
  if (typeof handler !== "function") throw new Error("dom-listen: handler is not a function");
  o = opts("dom-listen", o, ["capture", "passive"]);
  bools("dom-listen", o, ["capture", "passive"]);
  const t = target === "window" ? globalThis.window : globalThis.document;
  if (!t || typeof t.addEventListener !== "function") throw new Error(`dom-listen: no ${target}`);
  const st = { live: true, t, event, capture: o.capture ?? false };
  st.fn = (ev) => { if (st.live) handler(ev); };
  t.addEventListener(event, st.fn, { capture: st.capture, passive: o.passive ?? false });
  const pub = Object.freeze({ target, event });
  listeners.set(pub, st);
  return pub;
}
function unlisten(pub) {
  const st = listeners.get(pub);
  if (!st || !st.live) return;
  st.live = false;
  st.t.removeEventListener(st.event, st.fn, { capture: st.capture });
}

const observers = new WeakMap();
const WATCH = ["childList", "attributes", "characterData", "subtree"];
function watchOwned(sel, handler, o) {
  const doc = page("dom-watch");
  if (typeof handler !== "function") throw new Error("dom-watch: handler is not a function");
  o = opts("dom-watch", o, WATCH);
  bools("dom-watch", o, WATCH);
  const init = Object.keys(o).length === 0 ? { childList: true } : { ...o };
  if (!init.childList && !init.attributes && !init.characterData)
    throw new Error("dom-watch: one of childList, attributes, characterData must be true");
  const MO = globalThis.MutationObserver;
  if (typeof MO !== "function") throw new Error("dom-watch: no MutationObserver");
  const el = find("dom-watch", doc, sel);
  const st = { live: true };
  st.mo = new MO((records) => { if (st.live) handler(records); });
  st.mo.observe(el, init);
  const pub = Object.freeze({ selector: sel, ...init });
  observers.set(pub, st);
  return pub;
}
function unwatch(pub) {
  const st = observers.get(pub);
  if (!st || !st.live) return;
  st.live = false;
  st.mo.disconnect();
}

module.exports = {
  "dom-node": { acquire: nodeOwned, release: removeNode },
  "dom-listen": { acquire: listenOwned, release: unlisten },
  "dom-watch": { acquire: watchOwned, release: unwatch },
};
