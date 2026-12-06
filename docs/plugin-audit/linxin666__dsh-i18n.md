# @linxin666/dsh-i18n 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` 是空的 `apply` (`lib/index.js:3` ✔)；客户端 `lib/client.js`，`inject = ["locale"]` (`lib/client.js:1843` ✔)；无 provide。patch 插入行 `i18n` (`cordis.patch.yml:8-9` ✔)。
- 一句话功能：家族语言包。把 17 个家族命名空间 (`dsh-agents`、`pet`、`liangshen`、`remote-bridge`、`dsh-ssh`、`task-board` 等) 的俄语词典注册进 `locale` 服务。

## 客户端 (宿主为空)

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 只用已注入的 `locale`。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✓ | 无钩子、无补丁、无全局写入；只调用 `locale.register`。 |
| 1 | L1/L2 | ✓ | 一次同步循环。 |
| 2 | R1 | ✓ | 全部注册放在一个 `ctx.effect` 里，撤销时逐个 dispose (`lib/client.js:1848-1857` ✔)。 |
| 2 | R3 | △ | 注册的命名空间都**属于别的插件** (`lib/client.js:19,213,356,566,863,…` ✔)，名字本身不带本包前缀；注册失败被 `catch {}` 吞掉 (`:1852-1853` ✔)。别的俄语包或命名空间的主人自己也注册 `ru` 时，谁生效取决于顺序和 `locale` 的冲突策略。家族成员自己只注册 zh/en (如 dsh-pet `src/client/index.ts`)，本轮未找到实际撞名。 |
| 2 | R4 | ✓ | 无持久状态。 |
| 3 | C2 | △ | 因为吞错，实际登记的集合可能随激活顺序变化 (见 R3)；没有撞名时与调度无关。 |
| 3 | C1/C3/C4/C5 | ✓ | 无 provide，逆按句柄撤销，无子 fiber，不读分发结果。 |

**最高层**：3 (R3、C2 按 △ 计；前提是 `locale.register` 重复注册时显式失败，并且没有别的俄语包与它争同一个命名空间)。
**升级路径**：重复注册时不吞错，改为报告；或者由 `locale` 服务提供"按包分层"的词典，让翻译包作为某个命名空间的显式附加层，不必冒用主人的名字。
