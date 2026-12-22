"use strict";
// 包装层的载荷(docs/extensions/LAYERS.md):label 是这一层的名字,返回的包装把 next 的结果括起来,看得出链的次序。
module.exports = (label) => (next, name) => `${label}(${next(name)})`;
