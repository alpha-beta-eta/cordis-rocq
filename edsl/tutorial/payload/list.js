"use strict";
// 闭包载荷: 与 write.js 共用同一份资源, 列出笔记.
module.exports = (st) => () => st.notes.join("\n");
