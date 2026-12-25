"use strict";
// gate.js — 运行时的模块闸门:载荷 lint 的 effect-module 规则在运行时的对应(edsl/PROTOTYPE.md 10.22)。
//
// lint 静态地查载荷 require 了哪些模块,看不到 npm 包里面,也看不到运行时才拼出来的写法。闸门在 Node 的模块
// 解析上装一个同步钩子(module.registerHooks 的 resolve),按导入者的角色拒绝 lint 禁止的内建模块,用的是
// lint 的同一张表(roles.js):
//   闭包载荷  整张效应模块表(child_process、net、http、worker_threads、timers…)
//   资源模块  不拒绝(逃生口,5.2)
//   Worker 脚本  只拒绝逃出线程的(child_process、cluster、vm、inspector)
//
// 角色怎样来,与 lint 相同:rt.js 加载载荷时登记入口(enter):I.lazy 的是闭包,payload("p") 的是资源模块;
// Worker 脚本在它自己的线程里登记(worker 原语开线程时以 --require 预加载 gate-worker.js,同步钩子不被线程继承)。
// 被载荷 require 的模块(相对路径的帮手模块、npm 包,以及它们再 require 的)继承导入者的角色;同一个模块被两种
// 角色引用时按闭包算。角色变严时重查这个模块此前 require 过的东西(模块缓存里的模块不再运行顶层,不重查就漏了),
// 查出被禁的模块即拒绝这次 require,之后每次都拒绝。被拒绝的 require 抛 code 为 ERR_EDSL_GATE 的错误。
//
// 宿主不受影响:导入者不是载荷(没有角色)时钩子什么也不做;载荷 require 到宿主已经加载过的模块(在 require.cache
// 里而没有角色)时不给它角色,宿主的模块不会因为载荷碰过它而被拒绝。代价是这类模块里的 require 闸门看不到。
//
// import() 与 require 经同一个钩子(Node 22.22.1 实测),一样拒绝。管不到的(10.22,都是实测):
//   - process.getBuiltinModule:不经模块解析;
//   - 借宿主的 require:require.main.require、module.parent.require、process.mainModule.require、Module._load、
//     createRequire(宿主路径),导入者是宿主模块;
//   - Node 的相对解析缓存:同一目录、同一请求字符串再 require 时 Module._load 直接命中缓存,不再解析,钩子不运行。
//     所以角色变严的重查只在换了目录或写法时起作用;与资源模块同一目录的闭包载荷 require 同一个帮手模块,闸门看不到;
//   - 宿主已缓存的模块(见上)、原生插件里的代码,以及一切不经模块的效应(全局的 setTimeout、WebSocket、fetch)。
// 这些里大半 lint 报(global、dynamic、effect-api;同一个帮手模块被两种角色引用时 lint 按闭包查);闸门只是把
// effect-module 从"lint 查到的写法"补到"运行时真的发生的 require"。
//
// 默认不开:useGate() 打开(rt.js 与 cordis.js 都转出它),环境变量 EDSL_GATE=1 让 rt.js 加载时就打开(check.sh
// 用它让全部运行时测试在闸门下跑)。钩子是整个进程的,所以只开一次;useGate 返回的函数撤掉钩子(测试用)。

const Module = require("module");
const path = require("path");
const { fileURLToPath } = require("url");
const { builtin, effectModule, combine } = require("./roles.js");

const roles = new Map(); // 绝对路径 -> 角色
const deps = new Map(); // 绝对路径 -> Set:它 require 过的(内建模块记作 "node:名字",文件记绝对路径)
const tainted = new Map(); // 绝对路径 -> 错误信息:角色变严后查出被禁的依赖,之后每次 require 它都拒绝
let hooks = null;
let inWorker = false;

const NAMES = { closure: "closure payload", resource: "resource module", worker: "worker script" };
const edsl = path.resolve(__dirname, "..");
const rel = (f) => (f.startsWith(edsl + path.sep) ? path.relative(edsl, f).split(path.sep).join("/") : f);

function refusal(msg) {
  const e = new Error(`gate: ${msg} (edsl/PROTOTYPE.md 10.22)`);
  e.code = "ERR_EDSL_GATE";
  return e;
}
const forbidden = (file, role, b) => `${NAMES[role]} ${rel(file)} may not require "${b}"`;

// file: URL 或绝对路径 -> 绝对路径;别的(node:、data:、没有)-> null
function fileOf(u) {
  if (typeof u !== "string") return null;
  if (u.startsWith("file:")) return fileURLToPath(u);
  return path.isAbsolute(u) ? u : null;
}

// 登记载荷入口(rt.js 加载载荷之前调用)。闸门没开时什么也不做。
function enter(file, role) {
  if (hooks === null) return;
  raise(file, role);
}

// file 以角色 role 被引用:合并角色;变严了就重查它此前 require 过的东西
function raise(file, role) {
  const old = roles.get(file);
  const now = combine(old, role);
  if (now === old) return;
  roles.set(file, now);
  if (old === undefined) return;
  for (const d of deps.get(file) ?? []) {
    if (d.startsWith("node:")) {
      const b = d.slice(5);
      if (effectModule(now, b) && !tainted.has(file)) tainted.set(file, `${forbidden(file, now, b)} (required earlier, before it became a ${NAMES[now]})`);
    } else {
      raise(d, now);
      if (tainted.has(d) && !tainted.has(file)) tainted.set(file, tainted.get(d));
    }
  }
}

function record(file, d) {
  let s = deps.get(file);
  if (!s) deps.set(file, (s = new Set()));
  s.add(d);
}

function resolve(spec, context, next) {
  const r = next(spec, context);
  const parent = fileOf(context.parentURL);
  if (parent === null) {
    // Worker 线程里没有导入者的就是线程的入口脚本
    if (inWorker && context.parentURL === undefined) { const f = fileOf(r.url); if (f) raise(f, "worker"); }
    return r;
  }
  const role = roles.get(parent);
  if (role === undefined) return r; // 宿主的 require
  if (r.url.startsWith("node:")) {
    const b = builtin(r.url);
    if (b !== null && effectModule(role, b)) throw refusal(forbidden(parent, role, spec));
    if (b !== null) record(parent, `node:${b}`);
    return r;
  }
  const f = fileOf(r.url);
  if (f === null) return r;
  // 宿主已经加载过的模块不归载荷(见文件头)
  if (!roles.has(f) && Module._cache[f] !== undefined) return r;
  record(parent, f);
  raise(f, role);
  if (tainted.has(f)) throw refusal(tainted.get(f));
  return r;
}

// 打开闸门;返回撤掉钩子的函数。opts.worker:在 Worker 线程里(gate-worker.js 用)
function useGate(opts = {}) {
  if (opts.worker) inWorker = true;
  if (hooks === null) hooks = Module.registerHooks({ resolve });
  return () => { if (hooks !== null) { hooks.deregister(); hooks = null; } };
}

// worker 原语开线程时的选项:闸门开着就让线程预加载 gate-worker.js。execArgv 写出来就替换掉继承的,所以带上
// 本进程的,但去掉 --import/--loader 一类 ESM 预加载:Node 22 上线程里既有 module.register 的异步钩子、又有
// registerHooks 的同步钩子时,之后的每个 import 都抛 ERR_METHOD_NOT_IMPLEMENTED(resolveSync,实测 22.22.1;
// 主线程没有这个问题)。所以闸门开着时,线程不继承这类预加载(edsl/register.mjs 就是一个)。
const ESM_PRELOADS = new Set(["--import", "--loader", "--experimental-loader"]);
function workerOptions() {
  if (hooks === null) return {};
  const argv = [];
  for (let i = 0; i < process.execArgv.length; i++) {
    const a = process.execArgv[i];
    if (ESM_PRELOADS.has(a)) { i++; continue; }
    if ([...ESM_PRELOADS].some((p) => a.startsWith(p + "="))) continue;
    argv.push(a);
  }
  return { execArgv: [...argv, "--require", path.join(__dirname, "gate-worker.js")] };
}

const active = () => hooks !== null;
const roleOf = (file) => roles.get(path.resolve(file));

module.exports = { useGate, enter, workerOptions, active, roleOf };
