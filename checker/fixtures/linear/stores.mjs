// 线性一致性检查的两个对照 (research/verification.md T3; linear.mjs).
// 都是 key-value 存储, 操作里带 await (D6: 一个服务操作在内部等外部数据, 再写回).
const pause = (rnd) => new Promise((r) => (rnd() < 0.5 ? setImmediate(r) : setTimeout(r, Math.floor(rnd() * 3))))

// D6 列的典型错误: 先读一份快照, await, 再按快照写回. 两个并发的 set 会互相吞掉对方的写.
export class SnapshotStore {
  constructor(rnd) { this.rnd = rnd; this.map = new Map() }
  async set(k, v) { const next = new Map(this.map); await pause(this.rnd); next.set(k, v); this.map = next }
  async unset(k) { const next = new Map(this.map); await pause(this.rnd); next.delete(k); this.map = next }
  async get(k) { await pause(this.rnd); return this.map.get(k) }
}

// credentials-local 的纪律 (LocalCredentialProvider.enqueue): 写操作排进一条链, 链上一次一个,
// 在链里读当前状态、await、再一次性提交; 读直接读已提交的状态.
export class QueuedStore {
  constructor(rnd) { this.rnd = rnd; this.map = new Map(); this.ops = Promise.resolve() }
  enqueue(f) { const run = this.ops.then(f); this.ops = run.then(() => {}, () => {}); return run }
  set(k, v) { return this.enqueue(async () => { const next = new Map(this.map); await pause(this.rnd); next.set(k, v); this.map = next }) }
  unset(k) { return this.enqueue(async () => { const next = new Map(this.map); await pause(this.rnd); next.delete(k); this.map = next }) }
  async get(k) { await pause(this.rnd); return this.map.get(k) }
}
