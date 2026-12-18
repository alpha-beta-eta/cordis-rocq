"use strict";
// 闭包载荷: 构造时拿到资源本身 (程序交来的是句柄, 运行时在构造时换成资源), 往里写一条笔记.
module.exports = (st) => (text) => { st.notes.push(text); return `${st.name}: ${st.notes.length} notes`; };
