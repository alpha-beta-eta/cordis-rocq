"use strict";
// 全局的计时器 (lint 的 effect-api): 拿不到
module.exports = () => () => { setTimeout(() => {}, 0); return "scheduled"; };
