"use strict";
// 改内建原型: lockdown 之后冻结, 严格模式下抛 TypeError
Object.prototype.polluted = 1;
module.exports = () => () => "unreachable";
