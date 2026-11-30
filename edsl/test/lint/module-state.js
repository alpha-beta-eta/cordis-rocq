// role: closure
// expect: module-state module-state
// 模块级可变状态: 多个实例共享, 重载也不清. 不可变的分派表用 Object.freeze、给 module.exports 加常量, 不报
let calls = 0;
const cache = new Map();
const table = Object.freeze({ a: 1 });
module.exports = (k) => () => { cache.set(k, ++calls); return table.a; };
module.exports.version = 1;
