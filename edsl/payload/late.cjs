"use strict";
// racket/parts/late.rkt 的资源:记下获取时经引用取到的服务 (应当一律取不到) 与引用本身, 供测试检查。
const log = []; // payload-lint-allow module-state: 测试记录, 只供测试检查
module.exports = {
  acquire(name, refs) {
    const rec = { name, refs, atAcquire: refs.llm.get(), live: true };
    log.push(rec);
    return rec;
  },
  release(rec) { rec.live = false; rec.atRelease = rec.refs.llm.get(); },
  log,
};
