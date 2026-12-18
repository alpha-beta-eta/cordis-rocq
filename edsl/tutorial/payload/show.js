"use strict";
// 闭包载荷: 构造时拿到一个值, 调用时报出它.
module.exports = (label, v) => () => `${label} = ${v}`;
