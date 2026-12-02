# 逻辑原子性测试 (checker/linear.mjs)

每个对象 300 段随机历史: 2–3 个并发客户端, 每个 2–4 个操作, 三个键; 提交时的监听器与 update 的回调里重入读写。
"重入" 是监听器或回调发起的操作个数, "失败" 是返回错误的写 (介质写失败或键不在), "读到值" 是读到写入值的 get 个数。

## SnapshotStore (read, await, write back)

不是逻辑原子的。最短的违例历史 (6 个操作, [调用, 返回] 为逻辑时刻): 共 5854 个操作, 重入 3604 个, 失败 302 个, 1425 个 get 读到了值。

```
  c0        [0,9] set(c, 0.0)
  c1        [1,2] set(a, 1.0)
  c1        [3,4] set(b, 1.1)
  listener  [5,6] get(c) -> "0.0"
  listener  [7,8] get(a)
  c0        [10,11] set(c, 0.1)
```

## EagerBatchStore (notifies in the middle of a batch)

不是逻辑原子的。最短的违例历史 (25 个操作, [调用, 返回] 为逻辑时刻): 共 5375 个操作, 重入 3125 个, 失败 243 个, 1739 个 get 读到了值。

```
  c0        [0,2] set(b, 0.0)
  c1        [1,8] set(a, 1.0)
  c0        [3,10] update(c, +01) !! missing-key
  listener  [4,5] get(a) -> "1.0"
  listener  [6,7] get(c)
  c1        [9,12] unset(c)
  c0        [11,15] set(c, 0.2)
  c1        [13,22] unset(c)
  listener  [14,28] set(b, L14)
  c0        [16,33] set(c, 0.3)
  listener  [17,18] get(c)
  listener  [19,20] get(b) -> "0.0"
  listener  [21,39] set(c, L21)
  c1        [23,48] deleteMany([c,b]) -> 2
  listener  [24,25] get(b) -> "L14"
  listener  [26,27] get(c)
  listener  [29,30] get(c) -> "0.3"
  listener  [31,32] get(a) -> "1.0"
  listener  [34,35] get(c) -> "L21"
  listener  [36,37] get(b) -> "L14"
  listener  [38,49] set(b, L38)
  listener  [40,41] get(c)
  listener  [42,43] get(b) -> "L14"
  listener  [44,45] get(b)
  listener  [46,47] get(c)
```

## QueuedStore (one chain, commit then notify)

300 段历史全部可线性化。 共 5362 个操作, 重入 3112 个, 失败 245 个, 1722 个 get 读到了值。

