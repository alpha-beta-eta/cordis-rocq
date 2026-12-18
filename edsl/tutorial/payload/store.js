"use strict";
// 资源模块: 成对给出 acquire 与 release. release 必须是 acquire 的逆, 这是载荷义务 (edsl/EDSL.md 5.2).
module.exports = Object.freeze({
  acquire(name) { return { name, notes: [], open: true }; },
  release(st) { st.notes.length = 0; st.open = false; },
});
