"use strict";
// 闭包载荷: 工厂只收下参数, 交回宿主要调用的函数
const text = (store) => [`# ${store.title}`, ...store.notes.map((n, i) => `${i + 1}. ${n}`)].join("\n");
const factories = Object.freeze({
  render: () => (_args, value) => [{ type: "text", text: String(value) }],
  add: (store) => async (args) => {
    if (typeof args?.text !== "string" || args.text === "") throw new Error("note_add: text must be a non-empty string");
    store.notes.push(args.text);
    return `added note ${store.notes.length}`;
  },
  list: (store) => async () => text(store),
  page: (store) => (_req, res) => {
    res.setHeader("content-type", "text/plain; charset=utf-8");
    res.end(text(store));
  },
});
module.exports = (kind, ...args) => factories[kind](...args);
