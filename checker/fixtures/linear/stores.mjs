// 逻辑原子性测试的对照组 (DESIGN D6; linear.mjs)。都是 key-value 存储, 操作里带 await, 提交后通知监听器。
// 每个存储: set(k, v), unset(k), get(k), update(k, tag) (值后接 tag, 键不在时抛错), deleteMany(ks) (返回删掉几个),
// listen(f) (提交后同步调用 f, 即 domain/changed 一类的事件)。
const pause = (rnd) => new Promise((r) => (rnd() < 0.5 ? setImmediate(r) : setTimeout(r, Math.floor(rnd() * 3))))

class Base {
  constructor(rnd) { this.rnd = rnd; this.map = new Map(); this.listeners = [] }
  listen(f) { this.listeners.push(f) }
  notify(k) { for (const f of this.listeners) f(k) }
  async get(k) { await pause(this.rnd); return this.map.get(k) }
}

// D6 条件 1 的典型错误: 先读一份快照, await, 再按快照写回。两个并发的写会互相吞掉对方。
export class SnapshotStore extends Base {
  async set(k, v) { const next = new Map(this.map); await pause(this.rnd); next.set(k, v); this.map = next; this.notify(k) }
  async unset(k) { const next = new Map(this.map); await pause(this.rnd); next.delete(k); this.map = next; this.notify(k) }
  async update(k, tag) {
    const next = new Map(this.map); await pause(this.rnd)
    if (!next.has(k)) throw new Error('missing-key')
    next.set(k, next.get(k) + tag); this.map = next; this.notify(k); return next.get(k)
  }
  async deleteMany(ks) {
    const next = new Map(this.map); await pause(this.rnd)
    let n = 0; for (const k of new Set(ks)) if (next.delete(k)) n++
    this.map = next; for (const k of ks) this.notify(k); return n
  }
}

// dsh 的纪律 (credentials-local、storage-domain 的 enqueue): 写操作排进一条链, 链上一次一个; await 之后在一个同步
// 片段里提交, 提交完再通知。
export class QueuedStore extends Base {
  constructor(rnd) { super(rnd); this.ops = Promise.resolve() }
  enqueue(f) { const run = this.ops.then(f); this.ops = run.then(() => {}, () => {}); return run }
  set(k, v) { return this.enqueue(async () => { await pause(this.rnd); this.map.set(k, v); this.notify(k) }) }
  unset(k) { return this.enqueue(async () => { await pause(this.rnd); this.map.delete(k); this.notify(k) }) }
  update(k, tag) {
    return this.enqueue(async () => {
      if (!this.map.has(k)) throw new Error('missing-key')
      const v = this.map.get(k) + tag
      await pause(this.rnd); this.map.set(k, v); this.notify(k); return v
    })
  }
  deleteMany(ks) {
    return this.enqueue(async () => {
      const present = [...new Set(ks)].filter((k) => this.map.has(k))
      await pause(this.rnd)
      for (const k of present) this.map.delete(k)   // 先全部提交
      for (const k of present) this.notify(k)       // 再通知
      return present.length
    })
  }
}

// D6 条件 2 的错误: 批量删除逐个键地删、删一个通知一个。监听器在操作中途被调用, 读到的是删了一半的状态,
// 线性化点不唯一。(storage-domain 的 deleteMany 正是为此先全部删完再通知, 见 domain.ts 的注释。)
export class EagerBatchStore extends QueuedStore {
  deleteMany(ks) {
    return this.enqueue(async () => {
      await pause(this.rnd)
      let n = 0
      for (const k of new Set(ks)) if (this.map.delete(k)) { n++; this.notify(k) }
      return n
    })
  }
}
