# 线性一致性测试 (checker/linear.mjs)

每个对象 300 段随机历史, 2–3 个并发客户端, 每个 2–4 个操作, 两个键。读到值的 get 个数一并列出, 说明历史确实观察到了写。

## SnapshotStore (read, await, write back)

不可线性化。最短的违例历史 (4 个操作, [调用, 返回] 为逻辑时刻): 共 2250 个操作, 345 个 get 读到了值。

```
  c0 [0,5] set(a, 0.0)
  c1 [1,2] set(b, 1.0)
  c1 [3,4] set(a, 1.1)
  c0 [6,7] get(b) -> ∅
```

## QueuedStore (one operation chain)

300 段历史全部可线性化。 共 2250 个操作, 361 个 get 读到了值。

