"use strict";
// compartment.js — 闭包载荷在 SES Compartment 里加载(docs/EDSL.md 10.24;research/isolation.md 课题 2 第 2–4 步)。
//
// 只在 EDSL_SES=1 且 realm 已经 lockdown(globalThis.Compartment 存在)时用;rt.js 的 load 对闭包角色改走这里,
// 资源模块(逃生口,5.2)与 Worker 脚本照旧由 Node 加载。每次加载一个新的 Compartment:
//   - 全局只有 harden 过的 console 包装;没有 process、Buffer、setTimeout、fetch(lint 的 global、effect-api 两条
//     从"写不出"变成"拿不到",process.getBuiltinModule 这个闸门补不上的口子也随之关上);
//   - require 只给 lint 允许闭包用的内建模块,给的是 harden 过的浅包装,不是宿主的模块对象本身(冻结宿主的模块会挡住
//     宿主自己的猴补丁);相对路径的帮手模块在同一个 Compartment 里求值;npm 包不给(课题 2 第 5 步,没有做);
//   - lockdown 之后内建原型都已冻结,改 Object.prototype 之类在严格模式下抛 TypeError;写 globalThis 只写到
//     Compartment 自己的全局。
// 载荷的导出不 harden:载荷自己的函数对象可以有状态(如 echo.made 的测试计数),那是 lint 的 module-state 管的。

const fs = require("fs");
const path = require("path");
const { builtin, effectModule } = require("./roles.js");

function refusal(msg) {
  const e = new Error(`compartment: ${msg} (docs/EDSL.md 10.24)`);
  e.code = "ERR_EDSL_COMPARTMENT";
  return e;
}

// 宿主模块的浅包装:函数换成转发的新函数,再 harden 包装;宿主的模块对象不被冻结
function wrap(mod) {
  if (mod === null || (typeof mod !== "object" && typeof mod !== "function")) return mod;
  const w = {};
  for (const k of Object.keys(mod)) {
    const v = mod[k];
    w[k] = typeof v === "function" ? (...a) => v.apply(mod, a) : v;
  }
  return harden(w);
}

const hostConsole = console;
const safeConsole = () =>
  harden({
    log: (...a) => hostConsole.log(...a),
    error: (...a) => hostConsole.error(...a),
    warn: (...a) => hostConsole.warn(...a),
  });

function loadClosure(file) {
  if (typeof Compartment !== "function" || typeof harden !== "function")
    throw refusal("EDSL_SES=1 needs a locked-down realm (node -r test/ses/lockdown.cjs)");
  const c = new Compartment({ globals: { console: safeConsole() }, __options__: true });
  const cache = new Map(); // 绝对路径 -> module
  const rel = (f) => path.relative(path.resolve(__dirname, ".."), f).split(path.sep).join("/");
  function requireFrom(dir, from) {
    return harden((spec) => {
      const b = builtin(String(spec));
      if (b !== null) {
        if (effectModule("closure", b)) throw refusal(`closure payload ${rel(from)} may not require "${b}"`);
        return wrap(require(b));
      }
      if (spec.startsWith("./") || spec.startsWith("../") || path.isAbsolute(spec))
        return evalFile(require.resolve(path.resolve(dir, spec)));
      throw refusal(`closure payload ${rel(from)} may not require package "${spec}"`);
    });
  }
  function evalFile(f) {
    if (cache.has(f)) return cache.get(f).exports;
    const src = fs.readFileSync(f, "utf8");
    const module = { exports: {} };
    cache.set(f, module);
    const fn = c.evaluate(`(function (module, exports, require, __filename, __dirname) {${src}\n})`);
    fn(module, module.exports, requireFrom(path.dirname(f), f), f, path.dirname(f));
    return module.exports;
  }
  return evalFile(file);
}

module.exports = { loadClosure };
