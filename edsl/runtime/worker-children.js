"use strict";
// worker-children.js — worker 原语开的线程里预加载的文件(edsl/PROTOTYPE.md 10.56)。线程里起的子进程是操作系统进程,
// terminate 管不到;这里把 child_process 的 spawn、fork、exec、execFile 换成登记版:每起一个子进程就把 pid 经
// BroadcastChannel 报给主线程的 worker 原语,子进程退出时再报一次(负的 pid),释放 worker 时主线程终止还活着的那些。
// 换的是模块对象上的函数,所以 require、import 与 process.getBuiltinModule 拿到的都是登记版。同步的 *Sync 不换:
// 它们返回时子进程已经结束。频道名由主线程经 environmentData 交来;没有它(不是 worker 原语开的线程)什么也不做。
const { getEnvironmentData } = require("worker_threads");
const name = getEnvironmentData("edsl.children");
if (typeof name === "string") {
  const ch = new BroadcastChannel(name);
  ch.unref();
  // 不经 require:闸门开着时线程里第一个没有父模块的解析按 Worker 脚本查,会把这个文件当成入口而拒绝它
  const cp = process.getBuiltinModule("child_process");
  for (const fn of ["spawn", "fork", "exec", "execFile"]) {
    const orig = cp[fn];
    cp[fn] = function (...a) {
      const c = orig.apply(this, a);
      if (c && c.pid !== undefined) {
        const pid = c.pid;
        ch.postMessage(pid);
        c.once("exit", () => ch.postMessage(-pid));
      }
      return c;
    };
  }
}
