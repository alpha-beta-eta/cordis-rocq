"use strict";
// 交出 tcp 原语实际监听的地址(端口 0 时由系统选)。
module.exports = (s) => () => `${s.host}:${s.port}`;
