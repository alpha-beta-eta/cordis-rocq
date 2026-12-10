# drscrewdriver/dsh-prime-memory

- 包：dsh-prime-memory 0.26.72
- 提交到：https://github.com/drscrewdriver/dsh-prime-memory/issues
- 最新核对 (2026-12-06)：npm 0.31.2；源码 drscrewdriver/dsh-prime-memory@a4bdfd3 (2026-12-06，`package.json` 为 0.31.1)。下面以 npm 0.31.2 判定，位置写源码 `src/` 里的 (括号里是 0.31.2 `dist/` 的行号，与 0.31.0 相同)。

---

## Issue 1：每次插件重跑都给 process 多加一个 `beforeExit` 监听器和一个 500ms 定时器，从不移除

> 最新版核对：已修复 (0.29.5 起，见仓库 #51：`withFileLog` 改为具名 `onBeforeExit` 并返回 `close()`，里面 `clearInterval(timer)` + `process.off('beforeExit', onBeforeExit)` + `flushNow()`，`src/util/filelog.ts:92-111`；apply 里 `ctx.effect(() => () => fileLogger.close())`，`src/index.ts:126`。npm 0.31.0、0.31.2 同样如此)。不必提交。

**现象**

插件每启动一次 (停用再启用、改配置重载，或者它 inject 的任何一个服务重启引起的重跑)，`process` 上的 `beforeExit` 监听器就多一个，停用后也不减少。dsh 里会引起重跑的服务很多 (`webServer`、`tools`、`llm`，以及经宿主依赖连带重启的 `systemPrompt`、`webStartup` 等)，所以长时间运行的宿主上它会一直累积。每个监听器都持有当次启动的日志缓冲区闭包。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现，数 `process.listenerCount('beforeExit')`：

```
停用再启用：
  空宿主 (不装本插件)          0
  装上后                       1
  停用后                       1
  再启用后                     2

服务重启 (另一次运行，插件全部 fiber 一直 ACTIVE)：
  装上后                       1
  webServer 重启 1、2、3 次后   2、3、4
  再 tools 重启 1、2、3 次后    5、6、7
```

照做的办法：装上插件，在插件管理里停用再启用，或停用再启用 `webserver` 条目，每步之后看 `process.listenerCount('beforeExit')`。

**原因**

`apply` 里每次都调用 `withFileLog(dataDir, logger)` (`dist/index.js:127`)，它在 `dist/util/filelog.js:69-82`：

```js
const timer = setInterval(flushNow, FLUSH_INTERVAL_MS);
timer.unref?.();
process.once('beforeExit', () => {
    if (buffer.length > 0) { ... appendFileSync(logPath, batch.join(''), 'utf-8'); ... }
});
```

`process.once` 只在 `beforeExit` 真的触发时才自动移除，插件卸载时没有人移除它。同一处的 `setInterval` 也没有对应的 `clearInterval` (它 `unref` 了，不会挡住进程退出，但每次启动多一个每 500ms 运行的定时器，一直持有旧的闭包)。

**建议修法**

让 `withFileLog` 返回一个 `dispose`，在 apply 里立即登记：

```js
export function withFileLog(dataDir, logger) {
    ...
    const timer = setInterval(flushNow, FLUSH_INTERVAL_MS);
    timer.unref?.();
    const onBeforeExit = () => { /* 原来的同步落盘 */ };
    process.once('beforeExit', onBeforeExit);
    const dispose = () => {
        clearInterval(timer);
        process.off('beforeExit', onBeforeExit);
        flushNow();
    };
    return { debug, info, warn, error, dispose };
}

// dist/index.js
const fileLogger = withFileLog(dataDir, logger);
ctx.effect(() => () => fileLogger.dispose());
```

---

## Issue 2：启动中途抛错时，已经起来的 Worker、嵌入子进程等不会释放

> 最新版核对：仍存在 (npm 0.31.2，源码 a4bdfd3)。
> 已提交：https://github.com/drscrewdriver/dsh-prime-memory/issues/65 (2026-12-06)。
>
> 回复 (2026-12-08 核对)：已修复关闭 (12-07)：PR #69 合入 prerelease (`533fc02`)，清理登记挪到各创建点，apply 中途抛错时释放 Worker、嵌入管理器、外部驱动、定时器与数据库连接。

**现象**

`apply` 后半段任何一处抛错 (例如工具名撞名：`memory_search`、`memory_add` 这类通用名与别的记忆插件同装时会撞)，插件进入失败状态，但在那之前已经创建的后台记忆 Worker、本地嵌入服务、模型下载队列、外部记忆驱动等不会被释放，一直留到宿主进程退出。插件再启用时会再建一套。

读源码发现，未实际运行。

**复现**

1. 先装一个同样注册全局 `memory_search` 工具的插件 (或任何一个在 `registerMemoryTools` 之前抢占该名字的插件)。
2. 启用 dsh-prime-memory，插件因 `tool "memory_search" is already registered` 失败。
3. 按源码推断：`memory.db` 的后台 Worker 线程仍在 (可从进程的线程数看到)，停用插件也不会消失。

**原因**

这些资源只由 `apply` 末尾的一个统一的 `ctx.effect` 释放 (`src/index.ts:1006-1026`；`dist/index.js:932-956`)：

```js
ctx.effect(() => () => {
    disposed = true;
    ...
    runner.stop();
    embedManager?.dispose();
    downloader.dispose();
    void stores.backend?.dispose();
    void extAssembly.dispose();
    ...
});
```

而它们的创建远在这之前：`downloader` 在 `src/index.ts:185` (dist `:162`)，`extAssembly` 在 `:400` (dist `:370`)，后台 Worker 在 `:682` (`createMemoryBackend`，dist `:630`)。中间还有十几处 `await` (`roomRegistry.init()`、`memorySources.init()`、`skillStore.init()`、`recallUsage.init()`、`recallFeedback.init()`、`mdLedger.init()` 等，dist `:635-700`) 和 `registerMemoryTools` (`src/index.ts:903`，dist `:850`)，任何一处抛错，末尾那个 effect 都还没有登记。`db.close` 在 `src/index.ts:225` (dist `:194`) 单独提前登记了，所以数据库连接没有这个问题，注释里也说明了这样做的意图。

另外，`commands` 子 fiber 里惰性打开的只读连接 (`src/index.ts:230-238`；dist `:199-210`) 从不关闭：

```js
ctx.inject?.(['commands'], (scope) => {
    let ro = null;
    const reader = () => { ... ro = new DatabaseSync(memoryDbPath, { readOnly: true }); ... };
```

用过 `/memory` 命令之后，每次 `commands` 服务重启或插件重跑都会多留一条到 `memory.db` 的只读连接。

**建议修法**

每创建一项就紧接着登记它的释放，像 `db.close` 那样：

```js
const downloader = new ModelDownloadQueue(dataDir, { ... });
ctx.effect(() => () => downloader.dispose());

const extAssembly = await buildExtAssembly({ ... });
ctx.effect(() => () => { void extAssembly.dispose(); });

if (storageOk && !db.isDegraded()) {
    backend = await createMemoryBackend({ ... }, backend);
}
stores.backend = backend;
ctx.effect(() => () => { void stores.backend?.dispose(); });
```

Cordis 按 LIFO 执行 disposer，原来末尾那个 effect 里有顺序要求的部分 (先置 `disposed`、停 runner、冲刷 L0，再关 Worker 和库) 可以保留在末尾，只把"创建后立即登记"补在前面，各个 `dispose` 做成可重入即可。只读连接在 `commands` 子 fiber 里登记关闭：

```js
ctx.inject?.(['commands'], (scope) => {
    let ro = null;
    scope.effect(() => () => { try { ro?.close(); } catch {} ro = null; });
    ...
});
```

---

未写成 issue 的观察：工具名 `memory_search`、`memory_add`、`memory_write`、`conversation_search` 是通用名，与其他记忆插件同装时撞名的可能性较高，可以考虑加前缀。
