# Iris: the unloading guard on a heap

research/session-types.md 课题 E 的第一步,也是 research/verification.md T6 的地基。核心 (`theories/`) 不依赖 Iris,这里单独构建:

```sh
sh build.sh      # 需要 Iris 与 std++, Rocq Platform 9.1 自带
```

`Guard.v` 用 HeapLang (Iris 的并发语言,有堆与显式释放) 写一个 provision 的实现,并在 Iris 里证明它的安全性:

| 操作 | 实现 | 规格 |
|---|---|---|
| `new_prov v` | 状态格 `st` 与引用计数 `rc` (初值 0) | 得到 `is_prov γ p` (持久) |
| `resolve p` | `rc ≥ 0` 时 CAS 加一; `rc = -1` 时失败 | 返回 `NONE`,或返回 `SOME ()` 并给出客户引用 `client γ` |
| `use p` | 读 `st` | 持有 `client γ` 时安全 |
| `release p` | `rc` 减一 | 交回 `client γ` |
| `withdraw p` | 自旋直到 CAS `rc` 0 → -1 成功,再 `Free st` | 只要 `is_prov` |

不变式: `rc` 为非负的 m 时,权威计数是 m 且 `st` 已分配;为 -1 时计数为 0 且 `st` 已释放。客户引用是计数的一个片段,
所以持有它时 `rc` 至少是 1,`withdraw` 的 CAS 不会成功。这就是演算的守卫 `held` (`Ordering.unload_waits`) 在有堆、
有并发的实现里的读法:提供者等全部依赖者放下引用之后才回收,且回收之后不能再被解析 (对应 `provider_outlives`)。

`client_and_owner_safe` 把 Iris 的充分性定理用在一个并行程序上:一个客户 (resolve, use, release) 与一个撤回的
拥有者并行跑,任何交错都不卡住,所以客户不会读到已释放的格。`Print Assumptions` 为空。

不覆盖的:只有一个 provision,没有 fiber、撤销日志与依赖图;没有活性 (withdraw 可能一直自旋,演算里由终止定理保证
依赖者会卸载);与 `Calculus.step` 之间没有精化关系。把这些接上就是 T6。
