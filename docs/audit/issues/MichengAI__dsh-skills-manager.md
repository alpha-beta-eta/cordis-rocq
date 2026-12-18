# MichengAI/dsh-skills-manager

- 包：@michengai/dsh-skills-manager 1.5.0
- 提交到：https://github.com/MichengAI/dsh-skills-manager/issues
- 最新核对 (2026-12-06)：npm 1.5.7；源码 MichengAI/dsh-skills-manager@fec8c69 (2026-12-01)

---

## Issue 1：停用插件时，正在进行的 Git 拉取不会中止，最长再跑 15 分钟并继续写磁盘

> 最新版核对：仍存在 (npm 1.5.7，源码 fec8c69)。
> 已提交：https://github.com/MichengAI/dsh-skills-manager/issues/106 (2026-12-06)。
>
> 回复 (2026-12-07 核对)：已修复关闭 (12-07)：随 1.5.8 发布，插件生命周期接入 `AbortController`，停用时中止 Git 子进程并清理暂存目录。

**现象**

在技能管理界面添加或刷新一个 Git 仓库后，插件在后台起 `git init/fetch/...` 子进程。这时停用 dsh-skills-manager (或它 inject 的 `skills`、`tools`、`sessions` 任一服务重启导致插件重载)，这些 Git 子进程不会被结束，会一直跑到完成或超时 (默认 900 秒)；完成后已卸载实例的代码还会接着把暂存目录挪进缓存、改写 `repositories.json`。如果新实例这时也在刷新同一个仓库，两个实例各自的串行队列会同时写这个状态文件。

读源码发现，未实际运行。

**复现**

1. 在技能管理里添加一个较大的公开仓库，开始拉取。
2. 拉取过程中，在插件管理里停用 dsh-skills-manager。
3. 用任务管理器或 `ps` 查看：`git` 子进程仍在运行；拉取结束后，仓库缓存目录和 `repositories.json` 仍会被更新。

**原因**

Git 子进程在 `src/repository-git.ts:250-353` 的 `runGit` 里 `spawn`，只在超时 (`setTimeout`)、体积超限 (`setInterval` 看门狗) 或进程自己退出时结束：

```ts
const child = spawn(gitBinary, [...], { cwd, env: {...}, stdio: ..., detached: process.platform !== "win32" });
...
const timer = setTimeout(() => {
  killed = true;
  stopWatchdog();
  killProcessTree(child);
  reject(failure("Git 请求超时，请检查网络后重试", "error.repo.network"));
}, timeoutMs);
```

整个拉取由 `fetchGitRepository` (`src/repository-git.ts:481` 起，总超时 `options.timeoutMs ?? 900_000`) 串起多次 `runGit`，入口是 `/repositories/refresh` 路由 (`src/index.ts:734-737`) 调用的 `repositories.refresh` (`src/repositories.ts:746-800`，`:764` 调 `fetchGitRepository`)；界面上添加仓库时先 `add` 再立刻 `refresh` (`src/repository-ui.ts:1362`)，`add` 本身只用 `probeGitRemote` (`src/repositories.ts:717`，30 秒超时) 探一次连通性。这条链上没有任何东西接到插件的生命周期上：没有 `AbortSignal`，子进程也没有登记到 `ctx.effect`。

**建议修法**

在 apply 里建一个随插件卸载中止的 `AbortController`，一路传给 `fetchGitRepository` / `runGit`，中止时杀掉进程树：

```js
// src/index.ts
const lifetime = new AbortController();
ctx.effect(() => () => lifetime.abort());
const repositories = createRepositoryManager({ ..., signal: lifetime.signal });

// src/repository-git.ts 的 runGit
if (options.signal?.aborted) return Promise.reject(failure("插件已停用", "error.repo.aborted"));
...
const onAbort = () => { killed = true; stopWatchdog(); clearTimeout(timer); killProcessTree(child); reject(failure("插件已停用", "error.repo.aborted")); };
options.signal?.addEventListener("abort", onAbort, { once: true });
child.on("close", () => options.signal?.removeEventListener("abort", onAbort));
```

`fetchGitRepository` 的 `remainingTimeout()` 返回的选项里带上同一个 `signal` 即可。被中止的刷新走现有的 `scanError` 分支清掉暂存目录；卸载后的那段 `serialize(...)` 写回也可以在 `signal.aborted` 时直接跳过。

---

未写成 issue 的观察：工具名 `create_skill` 是通用名，与别的插件撞名时整个 `apply` 失败，技能管理界面的 48 条路由和外部 skill provider 都一起不在 (真实宿主上确认过；失败是看得见的)，可以考虑加前缀，或把工具单独放进一个子插件，撞名时只影响工具本身。
