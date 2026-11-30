"use strict";
// 交出 listen 原语实际监听的地址(端口 0 时由系统选,只有载荷知道)。
module.exports = (s) => () => `http://${s.host}:${s.port}/`;
