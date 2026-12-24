"use strict";
// 组合层的载荷(docs/extensions/LAYERS.md 2.3):按角色给出一层的函数,label 是这一层的名字,看得出各角色的次序。
//   args     把 label 追加到参数末尾
//   claim    第一个参数等于 label 时认领(与 run 成对)
//   run      认领者的结果
//   result   把 label 放到结果数组最前面
//   observe  记一次(只供测试检查)
//   around   调 go(),再记下它看到的参数(只供测试检查)
const seen = []; // payload-lint-allow module-state: 测试记录, 只供测试检查
const mix = (role, label) => {
  switch (role) {
    case "args": return (...a) => [...a, label];
    case "claim": return (x) => x === label;
    case "run": return (...a) => [`${label}!`, ...a];
    case "result": return (r) => [label, ...r];
    case "observe": return (...a) => { seen.push(`${label}:${a.join(",")}`); };
    case "around": return (go, ...a) => { const r = go(); seen.push(`~${label}:${a.join(",")}`); return r; };
    default: throw new Error(`mix: unknown role ${role}`);
  }
};
mix.seen = seen; // payload-lint-allow module-state: 测试记录, 只供测试检查
module.exports = mix;
