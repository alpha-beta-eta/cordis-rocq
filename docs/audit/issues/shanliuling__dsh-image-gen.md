# shanliuling/dsh-image-gen

- 包：dsh-image-gen 0.11.4
- 提交到：https://github.com/shanliuling/dsh-image-gen/issues
- 最新核对 (2026-12-06)：npm 0.12.6；源码 shanliuling/dsh-image-gen@9477ad9 (2026-12-04)

---

## Issue 1：停用插件后，订阅登录的 OAuth 回调服务器仍在监听，最长 10 分钟

> 最新版核对：仍存在 (npm 0.12.6，源码 9477ad9)。
> 已有相关 issue：#53 (closed，同一个回调服务器的 IPv6/IPv4 监听问题，与生命周期无关，不是重复)。
> 已提交：https://github.com/shanliuling/dsh-image-gen/issues/191 (2026-12-06)。
>
> 回复 (2026-12-08 核对)：已修复关闭 (12-07)：维护者确认是有效 bug，PR #193 合入 (回调服务器加中止信号、卸载时关闭，监听失败不再吞掉)。第三方的 PR #192 未合。

**现象**

在设置里点订阅登录 (ChatGPT / Grok / Antigravity) 后，插件在固定端口上起一个本地回调服务器 (1455、56121、51121)，等浏览器回调，最长 10 分钟。这期间停用 dsh-image-gen，这个服务器不会关，端口一直被占着，回调来了仍由已停用实例的代码处理 (换 token、写凭据)。

按源码推断，还有一个连带后果：停用再启用后的 10 分钟内重新发起同一家的登录，新实例的 `listen` 撞上 `EADDRINUSE`，错误被 `.catch(() => {})` 吞掉；浏览器回调落到旧服务器上，旧实例的 `pending` 表里没有新的 `state`，`completeLoginFromCallback` 抛 "login session expired; start again"，浏览器里显示插件的"登录失败，请返回设置重试"页，用户看到的是登录莫名失败。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现 (复现在 0.11.4 上做)，数进程里的 TCP 监听句柄 (`process.getActiveResourcesInfo()` 中的 `TCPServerWrap`)：

```
订阅登录 (chatgpt-sub)    POST 返回 200；TCPServerWrap 1 -> 2，多一个 Timeout
停用 dsh-image-gen        TCPServerWrap 仍是 2，Timeout 仍在 (回调服务器还在)
```

照做：设置里点 ChatGPT 订阅登录但不在浏览器里完成；到插件管理里停用 dsh-image-gen；`lsof -i :1455` (Windows 用 `netstat -ano | findstr 1455`) 仍能看到宿主进程在监听。

**原因**

`beginLogin` 在 HTTP 处理器里起服务器，返回的 promise 被丢弃 (`src/subscription/manager.ts:160-176`；0.12.6 `lib/index.js:12760`)：

```ts
startLoopback({
  redirectUri,
  onCode: async params => await this.completeLoginFromCallback(vendor, params.get('code') ?? '', params.get('state') ?? ''),
}).catch(() => { /* the HTTP response already carries the failure */ })
```

`startLoopback` (`src/subscription/loopback.ts:29-90`) 只在收到回调或 10 分钟超时 (`options.timeoutMs ?? 10 * 60 * 1000`，`:40`) 时 `server.close()`，没有别的关闭途径，也没有登记到任何 fiber 上。

**建议修法**

让 `startLoopback` 接受一个 `AbortSignal`，由插件 fiber 在卸载时中止；或者在订阅管理器里记下当前的服务器，用 `ctx.effect` 登记关闭：

```ts
export function startLoopback(options) {
    ...
    return new Promise((resolve, reject) => {
        const server = http.createServer(...);
        const stop = () => {
            if (state.done) return;
            state.done = true;
            clearTimeout(timer);
            server.close();
            reject(new Error("loopback aborted"));
        };
        options.signal?.addEventListener("abort", stop, { once: true });
        ...
    });
}

// apply 里
const loginAbort = new AbortController();
ctx.effect(() => () => loginAbort.abort());
// beginLogin 调 startLoopback({ ..., signal: loginAbort.signal })
```

同一家重复发起登录时，也可以先中止上一个还在等的服务器，再起新的，避免 `EADDRINUSE` 被吞掉。

---

## Issue 2：systemPrompt 子 fiber 里在根 ctx 上 `inject(["credentials"])`，systemPrompt 每重启一次就多一份 credentials 监听器

> 最新版核对：已修复 (提交 7998194，0.12.4 起：改成 `promptCtx.inject(['credentials'], ...)`，监听器随 systemPrompt 子 fiber 撤销，`src/index.ts:472-480`)。不必提交。

**现象**

`systemPrompt` 服务每换一次实例，插件根 fiber 上就多一个 credentials 子 fiber，以及两个 `credentials/*` 监听器；systemPrompt 离开时它们不撤，只在整个插件卸载时才撤。

在当前的 dsh (0.2.2-rc.5) 上**不会触发**：宿主的 `tools` 服务依赖 `systemPrompt`，插件 inject 了 `tools`，所以 systemPrompt 一重启整个插件都跟着重来，多出的子 fiber 被一起撤掉 (真实宿主上重启 systemPrompt 两次，监听器仍各 1 个)。在 systemPrompt 能单独重启、不连带 tools 的宿主上，重启三次后 credentials 上的监听器累积到 4 份 (在一个只实现了相关服务的简化宿主上验证)。写法本身有问题，宿主的依赖关系一变就会出现。

**复现**

在只重启 `systemPrompt`、不连带重启 `tools` 的环境里，重启 systemPrompt 三次，数 `credentials/reference-updated` 上来自 dsh-image-gen 的监听器：1 → 4。

**原因**

`lib/index.js:32603-32612`：

```js
ctx.inject(["systemPrompt"], (promptCtx) => {
    refreshImageToolContext();
    ctx.inject(["credentials"], (credentialCtx) => {   // 用的是外层 ctx
        credentialCtx.on("credentials/reference-updated", () => { refreshImageToolContext(); });
        credentialCtx.on("credentials/record-updated", () => { refreshImageToolContext(); });
    });
    ...
});
```

内层的 `ctx.inject` 用的是外层的根 `ctx`，所以新建的子 fiber 挂在根上，而不是 `promptCtx` 上；systemPrompt 子 fiber 每重跑一次就新建一个，旧的不随它撤销。而 `credentials` 本来就在插件的顶层 `inject` 里 (`lib/index.js:32263`)，这一层 inject 是多余的。

**建议修法**

把监听器移到 systemPrompt 回调之外，直接挂在根上 (credentials 已经注入)：

```js
ctx.on("credentials/reference-updated", () => { refreshImageToolContext(); });
ctx.on("credentials/record-updated", () => { refreshImageToolContext(); });

ctx.inject(["systemPrompt"], (promptCtx) => {
    refreshImageToolContext();
    promptCtx.effect(() => promptCtx.systemPrompt.context({ ... }));
    ...
});
```

或者至少改成 `promptCtx.inject(["credentials"], ...)`，让它随 systemPrompt 子 fiber 一起撤销。

---

未写成 issue 的观察：工具名 `generate_image`、`edit_image`、`canvas_state` 等不带前缀，与其他图像插件同装时可能撞名 (撞名时整个插件 FAILED，路由也一起不在，至少是看得见的失败)。
