"use strict";
// 假时钟:替换 rt.js 原语用的计时器(useClock),时间只在 advance 时前进,按到期先后逐个调用回调。
function fakeClock() {
  let now = 0, next = 1;
  const timers = new Map(); // id -> { f, at, every }
  const add = (f, ms, every) => { const id = next++; timers.set(id, { f, at: now + ms, every }); return id; };
  return {
    timers,
    live: () => timers.size,
    setTimeout: (f, ms) => add(f, ms, null),
    setInterval: (f, ms) => add(f, ms, ms),
    clearTimeout: (id) => { timers.delete(id); },
    clearInterval: (id) => { timers.delete(id); },
    advance(ms) {
      const end = now + ms;
      for (;;) {
        let id = null;
        for (const [k, t] of timers) if (t.at <= end && (id === null || t.at < timers.get(id).at)) id = k;
        if (id === null) break;
        const t = timers.get(id);
        now = t.at;
        if (t.every) t.at += t.every; else timers.delete(id);
        t.f();
      }
      now = end;
    },
  };
}
module.exports = { fakeClock };
