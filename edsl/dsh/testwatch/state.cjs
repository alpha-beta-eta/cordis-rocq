"use strict";
// 测试看守的状态 (资源模块): 去抖, 串行地跑命令, 记最近一次结果. 子进程与计时器都经调用期作用域 calls 获取,
// 所以释放只要停止接新活: 作用域比它先获取, 随后关闭时终止在途的子进程.
//
// 结果 ::= { outcome: "passed" | "failed" | "timeout" | "error", code, signal, ms, at, files: [路径], tail: 文本 }
const DEBOUNCE = 300;
const LIMIT = 10 * 60 * 1000;
const TAIL = 4000;
const IGNORED = Object.freeze([".git", "node_modules", "coverage", "dist", "out", ".cache"]);

const ignored = (file) => file.split(/[\\/]/).some((part) => IGNORED.includes(part));
const same = (a, b) => a.size === b.size && [...a].every((x) => b.has(x));

function acquire(calls, dir, command) {
  if (typeof dir !== "string" || dir === "") throw new Error("testwatch: dir must be a non-empty string");
  if (!Array.isArray(command) || command.length === 0 || !command.every((x) => typeof x === "string"))
    throw new Error("testwatch: command must be a non-empty list of strings");
  const [cmd, ...args] = command;
  const st = { closed: false, last: null, running: null, timer: null, loop: false };
  let pending = new Set(); // 还没有跑过的改动
  let echoed = new Set(); // 上一次运行期间的改动

  async function once(files) {
    const at = new Date().toISOString();
    const t0 = Date.now();
    let r;
    try {
      r = await calls.within((k) => Promise.race([
        k.run(cmd, args, { cwd: dir }),
        new Promise((done) => { k.timeout(LIMIT, () => done(null)); }),
      ]));
    } catch (e) {
      r = { error: String(e?.message ?? e) };
    }
    const base = { at, ms: Date.now() - t0, files, code: null, signal: null, tail: "" };
    if (r === null) return { ...base, outcome: "timeout" };
    if (r.error !== undefined) return { ...base, outcome: "error", tail: r.error };
    const text = [r.stdout, r.stderr].filter((s) => s !== "").join("\n");
    return { ...base, outcome: r.code === 0 ? "passed" : "failed", code: r.code, signal: r.signal, tail: text.slice(-TAIL) };
  }

  // 至多一个在跑; 在跑时再要求, 等同一次
  function run() {
    if (st.closed) return Promise.reject(new Error("testwatch: stopped"));
    if (st.running) return st.running;
    if (st.timer) { calls.release(st.timer); st.timer = null; }
    const files = [...pending].sort();
    pending = new Set();
    st.running = once(files).then((result) => {
      st.running = null;
      if (st.closed) throw new Error("testwatch: stopped while the tests were running");
      st.last = result;
      // 运行期间又有改动: 再跑一次. 连续两次运行期间改的是同一批文件, 多半是测试自己写的, 不再跟, 免得停不下来
      st.loop = pending.size > 0 && same(pending, echoed);
      echoed = new Set(pending);
      if (st.loop) pending = new Set();
      else if (pending.size > 0) schedule();
      return result;
    });
    return st.running;
  }

  function schedule() {
    if (st.timer) calls.release(st.timer);
    st.timer = calls.timeout(DEBOUNCE, () => { st.timer = null; run().catch(() => {}); });
  }

  return {
    st,
    run,
    changed(file) {
      if (st.closed || (typeof file === "string" && ignored(file))) return;
      pending.add(typeof file === "string" ? file : "(unknown)");
      if (!st.running) schedule();
    },
    snapshot: () => ({ command, dir, running: st.running !== null, waiting: st.timer !== null, loop: st.loop, last: st.last }),
  };
}

function release(s) { s.st.closed = true; }

module.exports = Object.freeze({ acquire, release });
