"use strict";
// 交给载荷构造的参数已 harden (edsl/PROTOTYPE.md 10.24, 课题 2 第 3 步): 改属性、改嵌套的属性、给函数对象加属性、换原型都抛 TypeError.
// 交回每一种尝试的结果 (threw 或 ok), 再交回一个流 (原型没冻结的 Node 对象) 是否仍可写.
module.exports = (cfg, fn, proc) => () => {
  const tries = [
    () => { cfg.x = 1; },
    () => { cfg.nested.y = 2; },
    () => { fn.extra = 3; },
    () => { Object.setPrototypeOf(cfg, null); },
    () => { cfg.list.push(4); },
  ];
  const r = tries.map((t) => { try { t(); return "ok"; } catch (e) { return e instanceof TypeError ? "threw" : "other"; } });
  r.push(Object.isFrozen(proc.stream) ? "frozen" : "writable");
  return r.join(",");
};
