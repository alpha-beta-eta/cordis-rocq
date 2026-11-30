"use strict";
// lint.js — 载荷 lint(docs/EDSL.md 5.1、10.15)。
//
// 用法: node lint.js out/racket/examples.js out/racket/dsh.js
//
// EDSL 的保证有一部分是"载荷满足纪律时成立"(5.1):载荷是不透明的 JS,演算看不见。这里静态检查那条纪律。
// 从生成的插件出发找载荷:I.lazy("p", …) 引用的是闭包载荷,payload("p") 引用的是资源模块;顺着相对的
// require 传递,被引用的模块继承引用者的角色(角色不一时按最严的闭包算)。worker 原语的脚本
// (prim("worker"), ["p", …])是 Worker 脚本,见下。
//
// 规则(id 用在报告与 allow 注释里):
//   effect-module  require 会直接作用于外部世界的模块(child_process、net、http、worker_threads、timers…):
//                  要经句柄或调用期作用域获取(c.process、c.listen…)
//   effect-api     直接起计时器(setTimeout…)、new WebSocket / Worker、fs.watch / watchFile:同上
//   global         碰 globalThis / global / window,或 process 上除只读常量(execPath、platform…)以外的东西
//   module-state   模块级可变状态:顶层的 let/var、顶层可变容器、顶层给属性赋值。状态要放在资源里,随卸载释放
//   top-level      模块顶层的调用(require、Object.freeze、Symbol 除外):模块顶层不能有外部效应(5.2)
//   dynamic        lint 追不到的写法:require/import 的参数不是字面量、import()、eval、Function
//   opaque-module  require 了 npm 包:lint 看不到里面
//   unresolved     相对的 require 找不到文件
// 资源模块是逃生口(5.2):它的 acquire/release 本来就直接作用于外部世界,逆是载荷义务,所以不查前两条;
// 其余照查(模块顶层仍不能有效应,模块级状态仍是跨实例共享的)。
// Worker 脚本跑在自己的线程里,线程 terminate 时它的事件循环上的句柄一并关掉(rt.js 的 worker 原语):
// 计时器、全局(线程自己的)、模块级状态(每个线程一份)、顶层效应都随线程拆除,所以 effect-api、global、
// module-state、top-level 不查;effect-module 只查会逃出线程的(child_process、cluster:起的是操作系统进程,
// terminate 管不到;vm、inspector:lint 追不到)。其余照查。
//
// 例外:在那一行行尾,或单独一行写在它上面:
//   // payload-lint-allow 规则[,规则]: 理由
// 理由必填。没有用上的 allow 也报错,免得例外清单烂掉。汇总列出全部逃生口与例外:它们就是可信基里还剩下的、
// lint 不替你担保的部分。
//
// 这是近似,不是证明:JS 太动态,追不全的写法报 dynamic,而不是放过。解析用 checker/setup.sh 装的 TypeScript。

const fs = require("fs");
const path = require("path");
const { builtinModules } = require("module");

const root = __dirname; // 载荷路径相对 edsl/(rt.js 的 payload 同)
const ts = require(path.resolve(root, "../checker/.tools/typescript/lib/typescript.js"));

const EFFECT_MODULES = new Set(["child_process", "net", "dgram", "http", "https", "http2", "tls", "worker_threads",
  "cluster", "timers", "timers/promises", "inspector", "vm"]);
const EFFECT_CALLS = new Set(["setTimeout", "setInterval", "setImmediate"]);
const EFFECT_NEW = new Set(["WebSocket", "Worker", "SharedWorker", "EventSource"]);
const FS_WATCH = new Set(["watch", "watchFile"]);
const PROCESS_READ = new Set(["execPath", "platform", "arch", "version", "versions", "release"]);
const TOP_CALL_OK = new Set(["require", "Symbol"]);
const RESOURCE_SKIPS = new Set(["effect-module", "effect-api"]);
const WORKER_SKIPS = new Set(["effect-api", "global", "module-state", "top-level"]);
const WORKER_ESCAPES = new Set(["child_process", "cluster", "vm", "inspector"]);
const RULES = ["effect-module", "effect-api", "global", "module-state", "top-level", "dynamic", "opaque-module", "unresolved"];
const ALLOW = /\/\/\s*payload-lint-allow\s+([\w,-]+)\s*(?::\s*(.*))?$/;

const builtin = (m) => {
  const n = m.startsWith("node:") ? m.slice(5) : m;
  return builtinModules.includes(n) || builtinModules.includes(n.split("/")[0]) ? n : null;
};

// 一个模块的检查:返回 { findings, allows, requires }
function lintModule(file, role) {
  const text = fs.readFileSync(file, "utf8");
  const sf = ts.createSourceFile(file, text, ts.ScriptTarget.Latest, true, ts.ScriptKind.JS);
  const lineOf = (n) => sf.getLineAndCharacterOfPosition(n.getStart(sf)).line;
  const findings = [];
  const requires = [];
  const fsNames = new Set(); // 绑定到 require("fs") 的名字
  const report = (node, rule, msg) => {
    if (role === "resource" && RESOURCE_SKIPS.has(rule)) return;
    if (role === "worker" && WORKER_SKIPS.has(rule)) return;
    const { line, character } = sf.getLineAndCharacterOfPosition(node.getStart(sf));
    findings.push({ file, line: line + 1, col: character + 1, rule, msg });
  };

  // allow 注释:行号(1 起) -> { rules, reason, used }
  const allows = new Map();
  text.split(/\r?\n/).forEach((l, i) => {
    const m = ALLOW.exec(l);
    if (!m) return;
    const own = l.trim().startsWith("//");
    const target = own ? i + 2 : i + 1; // 单独一行时管下一行
    allows.set(target, { at: i + 1, rules: m[1].split(","), reason: (m[2] ?? "").trim(), used: new Set() });
  });

  const isTop = (node) => node.parent && ts.isSourceFile(node.parent);
  const calleeName = (e) => (ts.isIdentifier(e) ? e.text : null);
  const isRequire = (n) => ts.isCallExpression(n) && calleeName(n.expression) === "require";
  const isFrozen = (n) => ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)
    && n.expression.expression.getText(sf) === "Object" && n.expression.name.text === "freeze";
  const moduleExportsTarget = (n) => {
    const t = n.getText(sf);
    return t === "module.exports" || t.startsWith("module.exports.") || t.startsWith("exports.");
  };
  // 去掉 require(…).x 之类的成员访问,看底下是不是 require
  const baseRequire = (n) => {
    while (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) n = n.expression;
    return isRequire(n) ? n : null;
  };

  function onRequire(node, spec) {
    if (spec.startsWith(".") || spec.startsWith("/")) { requires.push({ node, spec }); return; }
    const b = builtin(spec);
    if (b === null) return report(node, "opaque-module", `require("${spec}"):npm 包,lint 看不到里面`);
    if (role === "worker") {
      if (WORKER_ESCAPES.has(b)) report(node, "effect-module", `require("${spec}"):逃出 Worker 线程,terminate 管不到`);
      return;
    }
    if (EFFECT_MODULES.has(b)) report(node, "effect-module", `require("${spec}"):直接作用于外部世界,要经句柄或调用期作用域获取`);
  }

  function visit(node) {
    // require / import
    if (isRequire(node)) {
      const a = node.arguments[0];
      if (node.arguments.length === 1 && ts.isStringLiteralLike(a)) onRequire(node, a.text);
      else report(node, "dynamic", "require 的参数不是字面量,lint 追不到");
    }
    if (ts.isImportDeclaration(node) && ts.isStringLiteralLike(node.moduleSpecifier)) onRequire(node, node.moduleSpecifier.text);
    if (ts.isCallExpression(node) && node.expression.kind === ts.SyntaxKind.ImportKeyword)
      report(node, "dynamic", "import():lint 追不到");
    // fs 的绑定:const fs = require("fs") / const { watch } = require("fs")
    if (ts.isVariableDeclaration(node) && node.initializer && isRequire(node.initializer)) {
      const a = node.initializer.arguments[0];
      if (a && ts.isStringLiteralLike(a) && builtin(a.text) === "fs") {
        if (ts.isIdentifier(node.name)) fsNames.add(node.name.text);
        else if (ts.isObjectBindingPattern(node.name))
          for (const e of node.name.elements) {
            const prop = e.propertyName ? e.propertyName.getText(sf) : e.name.getText(sf);
            if (FS_WATCH.has(prop)) report(e, "effect-api", `fs.${prop}:监视器要随卸载关闭,用 watch 原语或 c.watch`);
          }
      }
    }
    // 调用
    if (ts.isCallExpression(node)) {
      const e = node.expression;
      const name = calleeName(e);
      if (name === "eval" || name === "Function") report(node, "dynamic", `${name}:lint 追不到`);
      if (ts.isPropertyAccessExpression(e) && ts.isIdentifier(e.expression)) {
        if (fsNames.has(e.expression.text) && FS_WATCH.has(e.name.text))
          report(node, "effect-api", `fs.${e.name.text}:监视器要随卸载关闭,用 watch 原语或 c.watch`);
      }
    }
    if (ts.isNewExpression(node)) {
      const name = calleeName(node.expression);
      if (name === "Function") report(node, "dynamic", "new Function:lint 追不到");
    }
    // 计时器、WebSocket、Worker:只要引用到这个名字就报(起别名 const t = setTimeout 也逃不过),属性名与声明除外
    if (ts.isIdentifier(node) && (EFFECT_CALLS.has(node.text) || EFFECT_NEW.has(node.text))) {
      const p = node.parent;
      const isName = (ts.isPropertyAccessExpression(p) && p.name === node) || (ts.isPropertyAssignment(p) && p.name === node)
        || ((ts.isVariableDeclaration(p) || ts.isParameter(p) || ts.isFunctionDeclaration(p)) && p.name === node)
        || ts.isBindingElement(p);
      if (!isName) report(node, "effect-api", EFFECT_CALLS.has(node.text)
        ? `${node.text}:直接起计时器,要用 c.timeout / c.interval 或 resource 原语`
        : `${node.text}:要用 connect 原语或调用期作用域`);
    }
    // 全局
    if (ts.isIdentifier(node) && ["globalThis", "global", "window"].includes(node.text)) {
      const p = node.parent;
      const isName = (ts.isPropertyAccessExpression(p) && p.name === node) || (ts.isPropertyAssignment(p) && p.name === node)
        || (ts.isVariableDeclaration(p) && p.name === node) || ts.isParameter(p);
      if (!isName) report(node, "global", `${node.text}:进程全局,跨实例共享,卸载不撤销`);
    }
    if (ts.isIdentifier(node) && node.text === "process") {
      const p = node.parent;
      const isName = (ts.isPropertyAccessExpression(p) && p.name === node) || ts.isParameter(p)
        || (ts.isVariableDeclaration(p) && p.name === node);
      if (!isName) {
        const ok = ts.isPropertyAccessExpression(p) && p.expression === node && PROCESS_READ.has(p.name.text);
        if (!ok) report(node, "global", `process${ts.isPropertyAccessExpression(p) && p.expression === node ? "." + p.name.text : ""}:进程全局(只读常量 ${[...PROCESS_READ].join("、")} 除外)`);
      }
    }
    // 模块顶层
    if (isTop(node)) {
      if (ts.isVariableStatement(node)) {
        const flags = node.declarationList.flags;
        if (!(flags & ts.NodeFlags.Const)) report(node, "module-state", "顶层的 let/var:模块级可变状态,要放在资源里");
        for (const d of node.declarationList.declarations) {
          const init = d.initializer;
          if (!init) continue;
          if (ts.isNewExpression(init) || ts.isArrayLiteralExpression(init) || ts.isObjectLiteralExpression(init))
            report(d, "module-state", `顶层的可变容器 ${d.name.getText(sf)}:模块级可变状态(不可变的用 Object.freeze)`);
          if (ts.isCallExpression(init) && !isFrozen(init) && !baseRequire(init)) {
            const n = calleeName(init.expression);
            if (!(n && TOP_CALL_OK.has(n))) report(init, "top-level", "模块顶层的调用:模块顶层不能有外部效应");
          }
        }
      }
      if (ts.isExpressionStatement(node)) {
        const x = node.expression;
        if (ts.isStringLiteral(x)) { /* "use strict" */ }
        else if (ts.isBinaryExpression(x) && x.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
          if (!moduleExportsTarget(x.left)) report(node, "module-state", `顶层给 ${x.left.getText(sf)} 赋值:模块级可变状态`);
        } else if (ts.isCallExpression(x) && !baseRequire(x)) report(node, "top-level", "模块顶层的调用:模块顶层不能有外部效应");
        else if (!ts.isCallExpression(x)) report(node, "top-level", "模块顶层的语句:模块顶层不能有外部效应");
      }
      if (ts.isExpressionStatement(node) || ts.isIfStatement(node) || ts.isForStatement(node) || ts.isWhileStatement(node)
          || ts.isForOfStatement(node) || ts.isForInStatement(node) || ts.isTryStatement(node)) {
        if (!ts.isExpressionStatement(node)) report(node, "top-level", "模块顶层的控制语句:模块顶层不能有外部效应");
      }
    }
    ts.forEachChild(node, visit);
  }
  visit(sf);

  // 按 allow 注释过滤
  const kept = [];
  for (const f of findings) {
    const a = allows.get(f.line);
    if (a && a.rules.includes(f.rule) && a.reason) { a.used.add(f.rule); continue; }
    kept.push(f);
  }
  for (const [, a] of allows) {
    const where = { file, line: a.at, col: 1 };
    for (const r of a.rules) if (!RULES.includes(r)) kept.push({ ...where, rule: "allow", msg: `allow 里没有规则 ${r}` });
    if (!a.reason) kept.push({ ...where, rule: "allow", msg: "allow 要写理由" });
    for (const r of a.rules)
      if (RULES.includes(r) && a.reason && !a.used.has(r)) kept.push({ ...where, rule: "allow", msg: `allow ${r} 没有用上` });
  }
  void lineOf;
  return { findings: kept, allows: [...allows.values()].filter((a) => a.reason).map((a) => ({ file, line: a.at, rules: a.rules, reason: a.reason })), requires };
}

// 从入口(载荷路径 -> 角色)出发,顺着相对 require 传递
function lint(entries) {
  const roles = new Map(); // 绝对路径 -> 角色
  const order = [];
  const queue = [];
  const want = (file, role) => {
    const old = roles.get(file);
    if (old === "closure" || old === role) return;
    roles.set(file, old === undefined ? role : "closure"); // 角色不一时按最严的闭包算
    if (old === undefined) order.push(file);
    queue.push(file);
  };
  for (const [p, role] of entries) want(path.resolve(root, p), role);
  const results = new Map();
  const extra = [];
  while (queue.length) {
    const file = queue.shift();
    if (!fs.existsSync(file)) { extra.push({ file, line: 1, col: 1, rule: "unresolved", msg: "找不到载荷文件" }); continue; }
    const r = lintModule(file, roles.get(file));
    results.set(file, r);
    for (const { node, spec } of r.requires) {
      const base = path.resolve(path.dirname(file), spec);
      const hit = [base, base + ".js", base + ".cjs", base + ".mjs", path.join(base, "index.js")].find((f) => fs.existsSync(f) && fs.statSync(f).isFile());
      if (!hit) {
        const sf = node.getSourceFile();
        const { line, character } = sf.getLineAndCharacterOfPosition(node.getStart(sf));
        r.findings.push({ file, line: line + 1, col: character + 1, rule: "unresolved", msg: `require("${spec}") 找不到` });
      } else want(hit, roles.get(file));
    }
  }
  const findings = [...extra];
  const allows = [];
  for (const file of order) {
    const r = results.get(file);
    if (!r) continue;
    findings.push(...r.findings);
    allows.push(...r.allows);
  }
  return { roles, order, findings, allows };
}

// 生成的插件 -> 入口
function entriesOf(genFiles) {
  const entries = new Map();
  for (const g of genFiles) {
    const s = fs.readFileSync(g, "utf8");
    for (const m of s.matchAll(/I\.lazy\("([^"]+)"/g)) entries.set(m[1], "closure");
    for (const m of s.matchAll(/\bpayload\("([^"]+)"\)/g)) {
      const old = entries.get(m[1]);
      entries.set(m[1], old === undefined || old === "resource" ? "resource" : "closure");
    }
    for (const m of s.matchAll(/prim\("worker"\), \["([^"]+)"/g)) {
      const old = entries.get(m[1]);
      entries.set(m[1], old === undefined || old === "worker" ? "worker" : "closure");
    }
  }
  return entries;
}

module.exports = { lint, lintModule, entriesOf, RULES };

if (require.main === module) {
  const gen = process.argv.slice(2);
  if (gen.length === 0) { console.error("用法: node lint.js <生成的插件.js> ..."); process.exit(2); }
  const { roles, order, findings, allows } = lint(entriesOf(gen));
  const rel = (f) => path.relative(root, f).split(path.sep).join("/");
  for (const f of findings) console.log(`${rel(f.file)}:${f.line}:${f.col}: ${f.rule}: ${f.msg}`);
  const count = (r) => order.filter((f) => roles.get(f) === r).length;
  console.log(`\n载荷模块 ${order.length} 个: 闭包 ${count("closure")}, 资源 (逃生口) ${count("resource")}, Worker 脚本 ${count("worker")}`);
  const hatches = order.filter((f) => roles.get(f) === "resource").map(rel);
  if (hatches.length) console.log(`逃生口 (release 逆 acquire 是载荷义务, lint 不担保):\n  ${hatches.join("\n  ")}`);
  if (allows.length) {
    console.log("例外 (lint 不担保):");
    for (const a of allows) console.log(`  ${rel(a.file)}:${a.line} ${a.rules.join(",")}: ${a.reason}`);
  }
  console.log(findings.length ? `\n${findings.length} 个问题` : "\n没有问题");
  process.exit(findings.length ? 1 : 0);
}
