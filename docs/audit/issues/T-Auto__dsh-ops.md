# T-Auto/dsh-ops

- 包：dsh-ops 0.5.5
- 提交到：https://github.com/T-Auto/dsh-ops/issues
- 最新核对 (2026-12-06)：npm 0.5.7；源码 T-Auto/dsh-ops@1caf4df (2026-12-03)

---

## Issue 1：PTC/discovery 提示段登记失败一次之后，共享的归属表里留下一行死记录，提示段序号此后每次重启都涨

> 最新版核对：仍存在 (npm 0.5.7，源码 1caf4df)。

**现象**

`dsh-ops:repository-tooling:mode-ptc` 这类提示段登记失败一次之后 (例如段名被别的插件占用、或宿主在 `systemPrompt.section` 上抛错)：

1. 失败的那个 consumer 在共享归属表 (`ownScopes` 的 `rows`) 里的记录不会移除。之后其他 consumer 每次 `notify`，这条死记录的 `changed` 仍会被调用，于是它照样给 agent 挂上 `ops_*` 工具，但已经没有任何监听器负责维护它们 (换预设、agent 结束时不会 detach)。在真实宿主上看到 ptc 预设的 agent 上仍挂着 18 个 `ops_*`。
2. 提示段名的序号不再归零。正常情况下段名是 `…:mode-ptc`、`…:mode-ptc:2`；失败一次后，之后每次重启插件序号都再涨 2，直到宿主重启。序号会进到提示的组装里。

正常路径 (没有失败过) 的停用是干净的。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现 (复现在 0.5.5 上做)：先用一个小插件占住段名 `dsh-ops:repository-tooling:mode-ptc`，再启用 dsh-ops：

| 步骤 | `consumer-ptc` | `repository-tooling:mode-ptc*` 段 |
|---|---|---|
| 装上后 | ACTIVE | `mode-ptc`、`mode-ptc:2` |
| 正常停用，再启用 (对照) | ACTIVE | `mode-ptc`、`mode-ptc:2` |
| 段名被占时启用 | 一个 FAILED：`prompt section "…:mode-ptc" is already registered` | (占位者的 `mode-ptc`)、`mode-ptc:2` |
| 停用，撤掉占位，再启用 | ACTIVE | `mode-ptc:3`、`mode-ptc:4` |
| 再正常停用、启用一次 | ACTIVE | `mode-ptc:5`、`mode-ptc:6` |

**原因**

`src/publication/ownership.ts` 的状态按插件树的根存在模块级 `WeakMap` 里 (`:6-14`)，所以跨插件重启共享。`ownScopes` 一调用就把 row 推进 `shared.rows` 并递增 `sequence` (`:16-17`)；只有 `dispose()` 把 row 移出，`rows` 清空时整族才删掉、序号才归零 (`:39`)。

而 `src/publication/ptc.ts` 在拿到 ownership (`:554`) 之后，先登记提示段，再在下一个 `ctx.effect` 里登记 `ownership?.dispose()`：

```ts
ctx.effect(() => prompt.section({ name: ownership!.sectionName(PTC_SECTION), order: 3252, interpolate: false, text: '' }), 'dsh-ops: progressive PTC guidance')   // :631
ctx.effect(() => async () => {                                                                                                         // :632
  stopped = true
  ...
  try { ownership?.dispose() } catch (error) { errors.push(error) }
```

`:631` 一抛错，`:632` 根本没有执行，这个 row 就永远留在 `rows` 里。由于 `stopped` 也只在那个 disposer 里置位，死记录的 `owns()` (`ownership.ts:22`) 仍返回真，`refresh` 仍会 attach agent。`src/discovery/controller.ts:261` 与 `:291`、`:301` 是同样的顺序 (先 `prompt.section`，后登记 `ownership?.dispose()`)。(0.5.7 打包产物里分别是 `lib/publication/ptc.js:509`、`:510-522` 与 `lib/discovery/controller.js:348`、`:360`。)

**建议修法**

拿到 ownership 后立刻登记它的释放，再做任何可能失败的登记：

```ts
ownership = await ownPtcScopes(ctx, refresh, gate.allows)
ctx.effect(() => async () => {
  stopped = true
  const results = await Promise.allSettled([...entries.keys()].map(detach))
  ...
  try { ownership?.dispose() } catch (error) { errors.push(error) }
  ...
}, 'dsh-ops: PTC lifecycle')
ctx.on('agent/created', ...)
...
ctx.effect(() => prompt.section({ ... }), 'dsh-ops: progressive PTC guidance')
```

discovery 那边同理，把 `src/discovery/controller.ts:301` 的 lifecycle effect 挪到 `:261` 之后。Cordis 按 LIFO 执行 disposer，这样拆除时提示段先撤、再 detach 与释放 ownership，顺序也合理。

---

未写成 issue 的观察：`agent/created` 处理器里在 agent 的 ctx 上开子插件 (`agent.ctx.plugin(...)`，如 `src/publication/native.ts:112`)，靠私有 Map 在插件卸载或 agent 销毁时手工回收；正常路径下没有看到残留。
