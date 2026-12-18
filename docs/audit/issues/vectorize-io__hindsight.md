# vectorize-io/hindsight

- Package: @vectorize-io/hindsight-coding-agents 0.9.1 (the dsh plugin, `exports["./dsh"]` = `dist/dsh.js`; source under `hindsight-integrations/coding-agents`)
- File at: https://github.com/vectorize-io/hindsight/issues
- Latest check (2026-12-06): npm 0.9.1; source vectorize-io/hindsight@42f863c (2026-12-04)

---

## Issue 1: dsh plugin: the git-log seed process keeps running after the plugin is disabled and after dsh exits

> Latest check: still present (npm 0.9.1, source 42f863c).

**What happens**

In the dsh (DeepSeek Harness) adapter, the first turn in a cold repository starts `node dist/deepen.js --repo <cwd> --gitlog-limit 300` as a detached, unref'd child. Nothing in the plugin keeps a handle to it, so it is not stopped when the plugin is disabled in dsh's plugin manager, nor when the dsh process exits. It keeps reading the git log and writing documents into the memory bank after the user has turned Hindsight off.

For the hook-based harnesses (Claude Code, Codex, ...) detaching makes sense, since the hook process exits right away. In dsh the plugin lives inside the long-running host process, so the seed can be tied to the plugin's lifetime instead.

**Reproduction**

Reproduced on a real dsh host (0.2.2-rc.5), with `HINDSIGHT_SERVER_MODE=self-hosted` and `HINDSIGHT_API_URL` pointing at a stub Hindsight server, and the session cwd set to a git repository with one commit. To keep the seed alive long enough to observe, the stub answered the seed's write requests after a 25 s delay.

1. Send the agent one message (one turn is enough; `agent/pre-step` fires before the model request).
2. Disable the Hindsight plugin in the plugin manager.
3. Kill the dsh host process tree.

```
after one turn          stub received 19 requests (documents, config, import, pages, memories, operations)
                        deepen.js: 1 process, parent = dsh host
after disabling plugin  plugin fiber DISPOSED; deepen.js still running
after killing dsh       deepen.js still running (it exited on its own later, once the stub went away)
```

**Cause**

`src/core/seed.ts:22-57` (`startBackgroundSeed`; `dist/dsh.js:433-456` in the 0.9.1 package):

```ts
const child = spawnFn(
  nodeBinary(),
  [
    enginePath,
    "--repo",
    repoDir,
    "--gitlog-limit",
    String(limit),
    ...(opts.harness ? ["--harness", opts.harness] : []),
  ],
  {
    detached: true,
    stdio: "ignore",
    windowsHide: true,
  }
);
...
child.on("error", () => {});
child.unref();
```

It is reached from the dsh hooks `agent/session-start` and `agent/pre-step` via `ensureSeeded` → `RuntimeCore.seedIfCold` → `buildSessionStartContext` → `startBackgroundSeed` (`src/dsh.ts:259-261`, `src/core/runtime.ts:154-183`, `src/core/session-start.ts:207-239`; `dist/dsh.js:19954-19956`, `:19601-19625`, `:19165-19167`). The dsh plugin's `apply` (`src/dsh.ts:540-561`; `dist/dsh.js:20119-20135`) only registers listeners and two `ctx.inject` scopes; no disposer ever reaches the child.

A related detail: `workspaces` and `liveAgents` are module-level Maps (`src/dsh.ts:177,184`; `dist/dsh.js:19925-19926`), so after disable/enable the new plugin instance reuses the old `RuntimeCore` objects (and their `seeded` promise), and `liveAgents` keeps references to agents of the disabled instance.

**Suggested fix**

Let the dsh adapter pass its own spawn that ties the child to the plugin's lifetime. `buildSessionStartContext` already accepts `startSeed`, so the change can stay inside `src/dsh.ts`, for example:

```ts
export function apply(ctx: Context) {
  const children = new Set<ChildProcess>()
  ctx.effect(() => () => {
    for (const child of children) child.kill()
    children.clear()
  })
  const startSeed = (repoDir: string, opts: SeedOptions) =>
    startBackgroundSeed(repoDir, {
      ...opts,
      spawn: (cmd, args, options) => {
        const child = spawn(cmd, args, { ...options, detached: false })
        children.add(child)
        child.on('exit', () => children.delete(child))
        return child
      },
    })
  // thread startSeed through RuntimeCore / buildSessionStartContext for the dsh harness
  ...
}
```

and move `workspaces` / `liveAgents` into `apply`, clearing them in a `ctx.effect` disposer, so a re-enabled plugin starts from fresh state.

If the intent is that the seed should always finish once started (to avoid a half-seeded bank), it would still help to skip starting it after the plugin has been disposed, and to document that a running seed outlives the plugin.

---

Not filed as an issue: with `serverMode: "daemon"`, `ensureDaemon` starts `dist/daemon-start.js` detached and unref'd, which launches `uvx hindsight-embed@...` (`src/core/daemon.ts:197-230,286`, `src/daemon-start.ts`; `dist/dsh.js:2773-2826` in the package). It also outlives the plugin and dsh, but this is an opt-in daemon shared across harnesses, so it looks intentional; found by reading the source only, not run.
