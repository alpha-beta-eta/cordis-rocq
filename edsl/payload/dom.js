"use strict";
// 客户端示例 badge 的载荷 (edsl/PROTOTYPE.md 10.60): 拿到 dom-node 的元素句柄, 拿不到 ctx.
const factories = Object.freeze({
  // 全局 keydown: 徽标显示最后按下的键
  key: (el) => (ev) => { el.textContent = String(ev.key); },
  // #log 下的变动: 徽标数新增的子节点
  count: (el) => (records) => {
    let n = 0;
    for (const r of records) n += r.addedNodes ? r.addedNodes.length : 0;
    el.setAttribute("data-count", String(Number(el.getAttribute("data-count") ?? "0") + n));
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
