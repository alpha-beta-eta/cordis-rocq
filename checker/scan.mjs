// scan.mjs — 静态扫描 dsh 插件 (docs/research/effects-coeffects.md 课题 C 第 2 步):
// 收集 inject 声明、对宿主服务的读取、provide 的服务名与字面的登记名, 报告
//   1. 未注入读取: 读了既没有 inject (含 ctx.inject 子 fiber 的列表) 也不是自己 provide 的服务 (审计的 S1);
//   2. 跨插件撞名: 同一服务、同一登记方法、同一个字面名字, 被两个以上插件登记 (审计的 R3);
// 再与 docs/audit/plugins/*.md 的 S1 判定逐个比较漏报与误报。
//
// 是 lint, 不是证明: 只认字面的键与名字; 动态拼出的键、经别名传递的 ctx、宿主自带的登记名都看不到。
// 服务名表 = 宿主的服务图 (lib/host-graph.json) ∪ 语料里任何插件 inject 或 provide 过的名字, 读取只在这张表上算。
//
// 运行 (WSL, node 22): node scan.mjs [插件名...]   结果写到 reports/scan.json 与 reports/scan.md
import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";
import { fileURLToPath, pathToFileURL } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const require = createRequire(import.meta.url);
const ts = require(path.join(here, ".tools/typescript/lib/typescript.js"));
const ROOT = process.env.PLUGINS_ROOT || "/mnt/d/dsh-plugins";
const AUDIT = path.join(here, "../docs/audit/plugins");
const OUT = process.env.CHECK_OUT || path.join(here, "reports");

const hostServices = Object.keys(JSON.parse(fs.readFileSync(path.join(here, "lib/host-graph.json"), "utf8")).entries);
const REG = new Set(["register", "registerTool", "registerProvider", "addProvider", "add", "route", "define",
  "registerCommand", "addTool", "registerSection", "registerPreset", "registerRoute"]);
const CTXLIKE = /^(ctx|context|root|_ctx|parentCtx|pluginCtx|hostCtx)$/i;

// 每个插件取最新版本的 package 目录
export function pluginDirs(names) {
  const all = fs.readdirSync(ROOT).filter((d) => fs.existsSync(path.join(ROOT, d)) && fs.statSync(path.join(ROOT, d)).isDirectory());
  const out = [];
  for (const name of names.length ? names : all) {
    const base = path.join(ROOT, name);
    if (!fs.existsSync(base)) continue;
    const vers = fs.readdirSync(base).filter((v) => fs.existsSync(path.join(base, v, "package")));
    if (!vers.length) continue;
    vers.sort((a, b) => a.localeCompare(b, undefined, { numeric: true }));
    const v = vers[vers.length - 1];
    out.push({ name, version: v, dir: path.join(base, v, "package") });
  }
  return out;
}

function sourceFiles(dir) {
  const out = [];
  const walk = (d) => {
    for (const e of fs.readdirSync(d, { withFileTypes: true })) {
      if (e.name === "node_modules" || e.name.startsWith(".") || e.name === "scripts" || e.name === "test") continue;
      const f = path.join(d, e.name);
      if (e.isDirectory()) walk(f);
      else if (/\.(c|m)?(j|t)sx?$/.test(e.name) && !/\.d\.ts$/.test(e.name) && !/\.min\.js$/.test(e.name) &&
               !/\.(test|spec)\.(c|m)?(j|t)sx?$/.test(e.name)) out.push(f);
    }
  };
  walk(dir);
  return out;
}

const lit = (n) => (n && (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) ? n.text : null);
const lits = (n) => {
  if (!n) return [];
  if (lit(n) !== null) return [lit(n)];
  if (ts.isArrayLiteralExpression(n)) return n.elements.map(lit).filter((x) => x !== null);
  if (ts.isObjectLiteralExpression(n)) // { required: [...], optional: [...] } 或 { svc: { required: true } }
    return n.properties.flatMap((p) => {
      if (!ts.isPropertyAssignment(p)) return [];
      const k = p.name && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name)) ? p.name.text : null;
      if (k === "required" || k === "optional") return lits(p.initializer);
      return k ? [k] : [];
    });
  return [];
};
const nameOf = (e) => (ts.isIdentifier(e) ? e.text : ts.isPropertyAccessExpression(e) ? e.name.text : null);
const ctxLike = (e) => {
  if (ts.isIdentifier(e)) return CTXLIKE.test(e.text);
  if (ts.isPropertyAccessExpression(e)) return CTXLIKE.test(e.name.text); // this.ctx, x.root
  return false;
};

function scanFile(file, acc) {
  const text = fs.readFileSync(file, "utf8");
  if (text.length > 12e6) return;
  const sf = ts.createSourceFile(file, text, ts.ScriptTarget.Latest, true,
    /\.tsx?$/.test(file) ? (file.endsWith("x") ? ts.ScriptKind.TSX : ts.ScriptKind.TS) : ts.ScriptKind.JS);
  const at = (n) => `${path.relative(acc.dir, file)}:${sf.getLineAndCharacterOfPosition(n.getStart(sf)).line + 1}`;
  const objs = new Map(); // 本文件里以对象字面量初始化的变量 (先序遍历, 用到之前一般已声明)
  // 登记名: 字面量; 或对象 (字面量, 或本文件里以对象字面量初始化的变量) 的 name / id 属性
  const regName = (a) => {
    if (!a) return null;
    if (lit(a) !== null) return lit(a);
    const o = ts.isObjectLiteralExpression(a) ? a : ts.isIdentifier(a) ? objs.get(a.text) : null;
    if (!o) return null;
    for (const q of o.properties)
      if (ts.isPropertyAssignment(q) && q.name && (q.name.text === "name" || q.name.text === "id") && lit(q.initializer) !== null)
        return lit(q.initializer);
    return null;
  };
  const visit = (n) => {
    // inject 声明: export const inject = ..., X.inject = ..., { inject: ... }
    if (ts.isVariableDeclaration(n) && n.name && ts.isIdentifier(n.name) && n.name.text === "inject" &&
        ts.isVariableStatement(n.parent?.parent) && n.parent.parent.parent === sf) // 模块顶层的 inject (不是 Vue 的 inject 函数)
      for (const s of lits(n.initializer)) acc.inject.add(s);
    if (ts.isVariableDeclaration(n) && n.name && ts.isIdentifier(n.name) && n.initializer &&
        ts.isObjectLiteralExpression(n.initializer)) objs.set(n.name.text, n.initializer);
    if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
        ts.isPropertyAccessExpression(n.left) && n.left.name.text === "inject")
      for (const s of lits(n.right)) acc.inject.add(s);
    // 插件对象 { name, inject, apply }: 要有 apply 兄弟属性, 以免把 Vue 组件的 inject 当成 Cordis 的
    if (ts.isPropertyAssignment(n) && n.name && (ts.isIdentifier(n.name) || ts.isStringLiteral(n.name)) && n.name.text === "inject" &&
        ts.isObjectLiteralExpression(n.parent) && n.parent.properties.some((q) => q.name && q.name.text === "apply"))
      for (const s of lits(n.initializer)) acc.inject.add(s);
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const m = n.expression.name.text;
      const recv = n.expression.expression;
      const a0 = n.arguments[0];
      // ctx.inject([...], cb): 子 fiber 的依赖
      if (m === "inject" && ctxLike(recv)) for (const s of lits(a0)) acc.scoped.add(s);
      // ctx.get("svc"[, false])
      if (m === "get" && lit(a0) !== null) acc.gets.push({ svc: lit(a0), at: at(n), ctx: ctxLike(recv) });
      // ctx.provide("svc"), ctx.set("svc", v)
      if ((m === "provide" || m === "set") && ctxLike(recv) && lit(a0) !== null) acc.provide.add(lit(a0));
      // ctx.<svc>.<register>("name", ...)
      if (REG.has(m) && ts.isPropertyAccessExpression(recv) && ctxLike(recv.expression)) {
        const nm = regName(a0);
        if (nm !== null) acc.regs.push({ svc: recv.name.text, m, name: nm, at: at(n) });
      }
      if (m === "command" && ctxLike(recv) && lit(a0) !== null) acc.regs.push({ svc: "commands", m, name: lit(a0), at: at(n) });
    }
    // class X extends Service { constructor(ctx) { super(ctx, "svc", ...) } }
    if (ts.isCallExpression(n) && n.expression.kind === ts.SyntaxKind.SuperKeyword && lit(n.arguments[1]) !== null)
      acc.provide.add(lit(n.arguments[1]));
    // ctx.svc (属性读取)
    if (ts.isPropertyAccessExpression(n) && ctxLike(n.expression))
      acc.props.push({ svc: n.name.text, at: at(n) });
    ts.forEachChild(n, visit);
  };
  visit(sf);
}

export function scanPlugin(p) {
  const acc = { dir: p.dir, inject: new Set(), scoped: new Set(), provide: new Set(), gets: [], props: [], regs: [] };
  for (const f of sourceFiles(p.dir)) {
    try { scanFile(f, acc); } catch (e) { acc.error = `${path.relative(p.dir, f)}: ${e.message}`; }
  }
  return acc;
}

function auditS1(name) {
  const f = path.join(AUDIT, `${name.replace(/^.*__/, "")}.md`);
  const alt = path.join(AUDIT, `${name}.md`);
  const file = fs.existsSync(alt) ? alt : fs.existsSync(f) ? f : null;
  if (!file) return null;
  const m = fs.readFileSync(file, "utf8").match(/\|\s*0\s*\|\s*S1\s*\|\s*(✓|△|✗)\s*\|/);
  return m ? m[1] : null;
}

export { hostServices };

// 作为脚本运行时才扫描并写报告 (predict.mjs 只借用上面的函数)
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const plugins = pluginDirs(process.argv.slice(2));
  const scans = plugins.map((p) => ({ ...p, s: scanPlugin(p) }));
  const known = new Set(hostServices);
  for (const { s } of scans) for (const x of [...s.inject, ...s.scoped, ...s.provide]) known.add(x);

  const rows = [];
  const regIndex = new Map(); // "svc\tm\tname" -> [{plugin, at}]
  for (const { name, version, s } of scans) {
    const declared = new Set([...s.inject, ...s.scoped, ...s.provide]);
    const reads = [...s.gets.filter((g) => known.has(g.svc)), ...s.props.filter((r) => known.has(r.svc))];
    const unin = new Map();
    for (const r of reads) if (!declared.has(r.svc)) { if (!unin.has(r.svc)) unin.set(r.svc, []); unin.get(r.svc).push(r.at); }
    for (const r of s.regs) {
      const k = `${r.svc}\t${r.m}\t${r.name}`;
      if (!regIndex.has(k)) regIndex.set(k, []);
      regIndex.get(k).push({ plugin: name, at: r.at });
    }
    const audit = auditS1(name);
    rows.push({ plugin: name, version, inject: [...s.inject].sort(), scoped: [...s.scoped].sort(), provide: [...s.provide].sort(),
      uninjected: Object.fromEntries([...unin].sort().map(([k, v]) => [k, v.slice(0, 3)])), registrations: s.regs.length,
      audit, error: s.error });
  }
  // slots 是扩展点: 本来就允许多个插件登记到同一个槽, 单列, 不算撞名
  const MULTI = new Set(["slots"]);
  const shared = [...regIndex].filter(([, v]) => new Set(v.map((x) => x.plugin)).size > 1)
    .map(([k, v]) => { const [svc, m, name] = k.split("\t"); return { svc, m, name, by: v }; });
  const collisions = shared.filter((c) => !MULTI.has(c.svc));
  const points = shared.filter((c) => MULTI.has(c.svc));

  // 与审计比较: 扫描报出未注入读取 ↔ 审计 S1 为 △ 或 ✗
  const cmp = rows.filter((r) => r.audit).map((r) => {
    const scanBad = Object.keys(r.uninjected).length > 0, auditBad = r.audit !== "✓";
    return { plugin: r.plugin, audit: r.audit, scan: scanBad ? "reads" : "clean",
      verdict: scanBad === auditBad ? "agree" : scanBad ? "scan only" : "audit only" };
  });

  fs.mkdirSync(OUT, { recursive: true });
  fs.writeFileSync(path.join(OUT, "scan.json"), JSON.stringify({ rows, collisions, points, compare: cmp }, null, 1) + "\n");
  const md = [];
  md.push("# 静态扫描 (checker/scan.mjs)", "", "由 `node scan.mjs` 生成。只认字面的键与名字, 是 lint, 不是证明。", "");
  md.push("## 未注入读取 (S1)", "", "| 插件 | 审计 S1 | 扫描 | 未注入读取的服务 (首处) |", "|---|---|---|---|");
  for (const r of rows) {
    const c = cmp.find((x) => x.plugin === r.plugin);
    const u = Object.entries(r.uninjected).map(([k, v]) => `\`${k}\` (${v[0]})`).join(", ") || "—";
    md.push(`| ${r.plugin} | ${r.audit ?? "—"} | ${c ? c.verdict : "—"} | ${u} |`);
  }
  const agree = cmp.filter((c) => c.verdict === "agree").length;
  md.push("", `与审计一致 ${agree}/${cmp.length}; 只有扫描报的 ${cmp.filter((c) => c.verdict === "scan only").length}, 只有审计报的 ${cmp.filter((c) => c.verdict === "audit only").length}。`, "");
  md.push("## 跨插件撞名 (R3)", "", "| 服务 | 方法 | 名字 | 插件 |", "|---|---|---|---|");
  for (const c of collisions) md.push(`| ${c.svc} | ${c.m} | \`${c.name}\` | ${c.by.map((b) => `${b.plugin} (${b.at})`).join("; ")} |`);
  if (!collisions.length) md.push("| — | — | — | — |");
  md.push("", "## 多个插件登记到同一个扩展点 (slots: 预期如此, 不算撞名)", "", "| 名字 | 插件 |", "|---|---|");
  for (const c of points) md.push(`| \`${c.name}\` | ${[...new Set(c.by.map((b) => b.plugin))].join(", ")} |`);
  md.push("", "## 每个插件扫到的字面登记名个数", "", "| 插件 | 个数 |", "|---|---|");
  for (const r of rows) md.push(`| ${r.plugin} | ${r.registrations} |`);
  fs.writeFileSync(path.join(OUT, "scan.md"), md.join("\n") + "\n");
  console.log(`scanned ${rows.length} plugins; agree with audit on S1: ${agree}/${cmp.length}; collisions: ${collisions.length}`);
}
