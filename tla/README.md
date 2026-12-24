# TLA+ 模型: 演算与 Cordis 式实现的有界精化

docs/research/verification.md T4。用模型检测回答在 Rocq 里改起来贵的问题: 放宽某个原子性假设会不会坏、坏在哪里。

| 文件 | 内容 |
|---|---|
| `Calculus.tla` | 演算的小模型: 每个组件一个 fiber, 无 spawn、无反应; 程序先 provide, 再对每个依赖键写两次自己的槽 (值 1、值 2); 服务是"每个写者一个槽"的存储, 逆是写回被覆盖的值。不同写者的操作可交换 (演算的恢复定理适用), 同一 fiber 的两次写不可交换, 所以乱序撤销看得见。编排 (insert、dispose) 有预算 |
| `Impl.tla` | Cordis 式实现: `L-Begin` 拆成"读目标"与"提交"两步 (中间是 await); 提交时可选做 epoch 复查 (`Recheck`); 撤销可选按任意次序 (`AnyOrder`, 即 `Promise.all` 并发跑 disposer, 差异 e; dsh 的 Cordis 与上游都如此, 只是按登记的逆序启动)。精化映射: `Pending` 的 fiber 当作 Inactive |
| `Rewind.tla` | 局部回卷 (docs/research/incremental.md 课题 B): 不提供键的 fiber 在部分依赖换了提供者时只撤到这些键上的操作之下, 保留其余, 等这些键重新可见后从回卷点继续 |
| `Tables.tla` | 组件表: A 提供 k1; B 依赖 k1、提供 k2; C 依赖 k1 与 k2 |
| `MC*.tla`, `*.cfg` | 模型与配置; `check.sh` 逐个跑 TLC 并比对期望 |

在 WSL 中运行 (Java 17, `tla2tools.jar` 1.8.0):

```sh
JAVA=<java> TLA2TOOLS=<tla2tools.jar> sh check.sh
```

## 结果 (预算 6, 3 个组件, 2 个键)

| 配置 | 检查 | 结果 |
|---|---|---|
| `MCCalc.cfg` | 演算: `ViewBound` (wf_view)、`ProviderOutlives`、`Recovery` (recovery_exact)、`QuietSettled` (quiet_settled), 以及弱公平下 `Converges` (最后一个输入之后落定并保持, ESR) | 通过, 3522 个状态 |
| `ImplRecheck.cfg` | 拆开的 Begin 加 epoch 复查、LIFO 撤销: 精化演算 (`Refines`, 即 `Abs!SafeSpec`), 映射下的 `ViewBound`、`Recovery`, 以及 `IConverges` | 通过, 4489 个状态 |
| `ImplNoRecheck.cfg` | 拆开的 Begin, 不复查 | 违反 `ViewBound`: B 读到 A 的 k1 (pid 1) 后, A 被 dispose、卸载并撤回 k1 (B 还没有视图, 守卫 `held` 拦不住), B 再按旧视图提交, 解析到一个已经不存在的 provision。这就是 DESIGN D6 的 TOCTOU |
| `ImplNoRecheckRefines.cfg` | 同上, 只查精化 | 违反 `Refines`: 这一步提交不是演算的任何一步 |
| `Rewind.cfg` | 局部回卷: `ViewBound`、`ProviderOutlives`、`Recovery`、`RQuietSettled`, 终态与整体重载相同 (`Canonical`), 弱公平下收敛 (`RConverges`) | 通过, 5861 个状态。第一版只允许被 dispose 时放弃回卷, TLC 找到反例: C 回卷后等 k2, k2 的提供者 B 被 dispose, C 永远停在 Loading。改成等待时随时可以退回整体卸载之后通过 |
| `RewindVacuity.cfg` | 有保留了操作的回卷真的发生 (`NeverKeeps` 应被违反) | 违反, 即部分回卷不是空转 |
| `ImplAnyOrder.cfg` | 并发撤销 (任意次序) | 违反 `Recovery`: B 写了 1 又写了 2, 撤销时先撤"写 1"(写回 0) 再撤"写 2"(写回 1), 卸载完槽里留着 1 |

所以在这张表上: 两段式提交只要在提交前复查目标就精化演算, 不复查就不精化; 同一 fiber 的撤销必须后进先出, 并发跑
disposer 的恢复只对彼此可交换的逆成立。这两条是 DESIGN 中给 Cordis 的建议 (D6 的 epoch 检查、差异 e 改串行 LIFO)
在有界模型上的具体依据。

## 不覆盖的

- 模型是演算的另一份写法, 与 Rocq 的 `Calculus.v` 之间没有机械的对应; 两边一致只靠逐条对照规则。
- 局部回卷后来在 Rocq 里做成了扩展 (`theories/Ext/Rewind.v`: 安全、恢复、与整体重载合流 `rewind_confluence`;
  `theories/Ext/RewindTerm.v`: 终止), 但与这里的模型同样没有机械的对应。
- 没有 spawn、反应、重启、失败重置, 也没有可选依赖 (T4 第 4 条, M7 的活锁) 与服务内部的 await (那是 T3,
  见 `checker/linear.mjs`)。
- 有界: 3 个组件、2 个键、预算 6。
