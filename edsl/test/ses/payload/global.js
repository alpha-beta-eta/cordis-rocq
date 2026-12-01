"use strict";
// 写 globalThis: 只写到 Compartment 自己的全局, 宿主看不到; process 在这里不存在
module.exports = () => { globalThis.leak = 1; return () => typeof process + "," + typeof globalThis.leak; };
