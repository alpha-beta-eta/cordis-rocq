"use strict";
// 覆盖式写法的 dns 解析序(只用于 docs/extensions/LAYERS.md stage L4 的对照,edsl-dns4-ow、edsl-dns6-ow):
// acquire 记下旧值再写,release 写回旧值。即 whale 改写原先的 dns 资源。一个插件单独用时没事;两个插件交错卸载,
// 先装的先卸,就把后装的那个的值换成两者都没装时的值,后装的再卸又写回先装的值(Layer.v 的 layer_vs_store)。
const dns = require("dns");
module.exports = Object.freeze({
  acquire(order) { const prev = dns.getDefaultResultOrder(); dns.setDefaultResultOrder(order); return prev; },
  release(prev) { dns.setDefaultResultOrder(prev); },
});
