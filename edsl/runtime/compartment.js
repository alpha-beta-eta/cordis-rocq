"use strict";
// compartment.js — 闭包载荷在 SES Compartment 里加载(edsl/PROTOTYPE.md 10.24;docs/research/isolation.md 课题 2 第 2–4 步)。
//
// 只在 EDSL_SES=1 且 realm 已经 lockdown(globalThis.Compartment 存在)时用;rt.js 的 load 对闭包角色改走这里,
// 资源模块(逃生口,5.2)与 Worker 脚本照旧由 Node 加载。每次加载一个新的 Compartment:
//   - 全局只有 harden 过的 console 包装;没有 process、Buffer、setTimeout、fetch(lint 的 global、effect-api 两条
//     从"写不出"变成"拿不到",process.getBuiltinModule 这个闸门补不上的口子也随之关上);
//   - require 只给 lint 允许闭包用的内建模块,给的是 harden 过的浅包装,不是宿主的模块对象本身(冻结宿主的模块会挡住
//     宿主自己的猴补丁);相对路径的帮手模块在同一个 Compartment 里求值;
//   - npm 包只给策略里列出的(课题 2 第 5 步,LavaMoat 的做法缩到最小):EDSL_SES_POLICY 指向一个 JSON,
//       { "paths": [解析包的额外目录], "packages": { 包名: { "builtins": [内建模块], "globals": [全局名] } } }
//     每个包在自己的 Compartment 里求值,全局只有 console 与它的 globals(给的是宿主的那个对象本身,不包装:Buffer 一类要
//     保持 instanceof,授予即信任,策略是作者的决定),require 只给它的 builtins(给模块本身:浅包装装不下
//     class extends require("events") 这类用法;代价是包能改那个内建模块对象与它没冻结的原型,比如
//     EventEmitter.prototype,这是剩下的口子)、自己包里的相对路径、以及同样列在策略里的包;原生扩展 (.node) 一律拒绝。闭包纪律(lint 的效应模块表)不管包:包的权限就是策略写的那些。没有策略或不在策略里的包
//     照旧拒绝;
//   - lockdown 之后内建原型都已冻结,改 Object.prototype 之类在严格模式下抛 TypeError;写 globalThis 只写到
//     Compartment 自己的全局。
// 载荷的导出不 harden:载荷自己的函数对象可以有状态(如 echo.made 的测试计数),那是 lint 的 module-state 管的。

const fs = require("fs");
const path = require("path");
const { builtin, effectModule } = require("./roles.js");

function refusal(msg) {
  const e = new Error(`compartment: ${msg} (edsl/PROTOTYPE.md 10.24)`);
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

// npm 包的策略(EDSL_SES_POLICY),读一次
let policyCache;
function policy() {
  if (policyCache !== undefined) return policyCache;
  const f = process.env.EDSL_SES_POLICY;
  policyCache = f ? JSON.parse(fs.readFileSync(f, "utf8")) : { paths: [], packages: {} };
  policyCache.paths ??= [];
  policyCache.packages ??= {};
  return policyCache;
}
// 包名:"a" 或 "@s/a",去掉子路径
const pkgName = (spec) => spec.split("/").slice(0, spec.startsWith("@") ? 2 : 1).join("/");
// 解析出的文件所在的包根:.../node_modules/<包名>
function pkgRoot(file, name) {
  const marker = path.sep + "node_modules" + path.sep + name.split("/").join(path.sep) + path.sep;
  const i = file.lastIndexOf(marker);
  return i < 0 ? null : file.slice(0, i + marker.length - 1);
}

function loadClosure(file) {
  if (typeof Compartment !== "function" || typeof harden !== "function")
    throw refusal("EDSL_SES=1 needs a locked-down realm (node -r test/ses/lockdown.cjs)");
  const pol = policy();
  const rel = (f) => path.relative(path.resolve(__dirname, ".."), f).split(path.sep).join("/");
  // 一次加载:载荷自己 (pkg 为 null) 一个 Compartment, 每个包各一个
  const comps = new Map(); // 包名或 null -> { c, root }
  const cache = new Map(); // 绝对路径 -> module
  function compFor(pkg, root) {
    if (comps.has(pkg)) return comps.get(pkg);
    const globals = { console: safeConsole() };
    for (const g of pkg === null ? [] : pol.packages[pkg].globals ?? []) globals[g] = globalThis[g];
    const entry = { c: new Compartment({ globals, __options__: true }), root };
    comps.set(pkg, entry);
    return entry;
  }
  function requireFrom(dir, from, pkg) {
    const who = pkg === null ? `closure payload ${rel(from)}` : `package ${pkg} (for ${rel(file)})`;
    return harden((spec) => {
      spec = String(spec);
      const b = builtin(spec);
      if (b !== null) {
        const ok = pkg === null ? !effectModule("closure", b) : (pol.packages[pkg].builtins ?? []).includes(b);
        if (!ok) throw refusal(`${who} may not require "${b}"`);
        // 包拿到的是模块本身:浅包装装不下包的用法 (class extends require("events")),授予即信任,见文件头
        return pkg === null ? wrap(require(b)) : require(b);
      }
      if (spec.startsWith("./") || spec.startsWith("../") || path.isAbsolute(spec)) {
        const f = require.resolve(path.resolve(dir, spec));
        // 包里的相对路径不能走出包
        if (pkg !== null && !f.startsWith(comps.get(pkg).root + path.sep)) throw refusal(`${who} may not reach outside its package: ${spec}`);
        return evalFile(f, pkg);
      }
      const name = pkgName(spec);
      if (!Object.hasOwn(pol.packages, name)) throw refusal(`${who} may not require package "${spec}"`);
      const f = require.resolve(spec, { paths: [dir, ...pol.paths] });
      const root = pkgRoot(f, name);
      if (root === null) throw refusal(`${who}: package ${name} resolved outside node_modules (${f})`);
      compFor(name, root);
      return evalFile(f, name);
    });
  }
  function evalFile(f, pkg) {
    if (cache.has(f)) return cache.get(f).exports;
    // 原生扩展进不了 Compartment;包常在 try 里试着加载它,拒绝就是退回纯 JS 的实现
    if (f.endsWith(".node")) throw refusal(`native addon ${f} cannot be loaded in a compartment`);
    const module = { exports: {} };
    cache.set(f, module);
    const src = fs.readFileSync(f, "utf8");
    if (f.endsWith(".json")) { module.exports = JSON.parse(src); return module.exports; }
    const { c } = compFor(pkg, null);
    const fn = c.evaluate(`(function (module, exports, require, __filename, __dirname) {${src}\n})`);
    fn(module, module.exports, requireFrom(path.dirname(f), f, pkg), f, path.dirname(f));
    return module.exports;
  }
  return evalFile(file, null);
}

module.exports = { loadClosure };
