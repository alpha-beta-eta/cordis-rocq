# mario841859784/dsh-onebot

- 包：dsh-onebot-qq 0.11.0
- 提交到：https://github.com/mario841859784/dsh-onebot/issues
- 最新核对 (2026-12-06)：npm dsh-onebot-qq 0.11.2；源码 mario841859784/dsh-onebot@a6ab55b (2026-11-28)

---

## Issue 1：反向模式没填 accessToken 时，插件显示为已启用，实际既没监听端口也没挂上会话监听

> 最新版核对：仍存在 (npm 0.11.2，源码 a6ab55b)。
> 已有相关 issue：#37 (closed，同一问题。维护者回复 f809d27 / v0.9.16 已修复、"正确置为失败状态"，但那次只加了错误日志与回滚，fiber 仍是 ACTIVE，下面的复现在 0.11.0 上做)。提交时宜作为 #37 的跟进，正文开头引用 #37，说明还差的是状态这一半。
> 已提交：https://github.com/mario841859784/dsh-onebot/issues/72 (2026-12-06)。
>
> 回复 (2026-12-07 核对)：已修复关闭 (12-06)：由提交 `2e5c0e6` 关闭，把只取决于配置的守卫提到 apply 的同步部分；作者没有留言。

**现象**

把连接模式改成 reverse 但 `accessToken` 留空，插件在插件管理里仍是正常 (ACTIVE) 状态，但 QQ 那一侧的 WebSocket 服务器没有开，`session/event`、`session/flush` 两个监听器也不在，NapCat 拨不进来，QQ 消息没有任何反应。唯一的线索是日志里一行 `dsh-onebot 启动失败: reverse mode requires a non-empty accessToken`。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现 (复现在 0.11.0 上做；宿主只有回环网络，没有接 NapCat，从进程的 TCP 监听句柄数看服务器在不在，宿主自己的 webServer 占 1 个)：

```
装上后 (正向模式)                     ACTIVE；session/event、session/flush 监听器各 1
改成反向模式，accessToken 留空          ACTIVE；两个监听器都不在；TCPServerWrap 1 (服务器没开)
补上 accessToken                      ACTIVE；监听器各 1；TCPServerWrap 2
```

照做：设置里把模式改成 reverse，accessToken 留空保存，插件重载后看插件管理里的状态，再 `netstat` 看 8643 端口。

**原因**

检查在 `startReverseServer` 里 (`src/connection.ts:350-353`；`lib/connection.js:287-290`)：

```ts
if (this.config.accessToken === '') {
  throw new Error('reverse mode requires a non-empty accessToken')
}
```

它在异步的 `ctx.effect` 里经 `connection.start()` 被调用 (`src/index.ts:870-904`)。插件在 catch 里回滚了已启动的部分并重新抛出 (注释 #37 已经说明)，但 async effect 的 rejection 会被 Cordis 吞掉，fiber 仍是 ACTIVE。#37 的修复补上了日志与回滚，状态这一半没有变。所以这个可以在启动前就确定的配置错误，最后表现成"插件在、功能不在"。

**建议修法**

这类只取决于配置的检查，放到 `apply` 的同步部分、在 `ctx.effect` 之前做，抛出的错误会让插件进入失败状态，插件管理里能直接看到原因：

```ts
export function apply(ctx: Context, config: Config): void {
    config = resolveDeprecatedConfig(config)
    if (config.mode === 'reverse' && config.accessToken === '') {
        throw new Error('dsh-onebot: reverse mode requires a non-empty accessToken');
    }
    ...
    ctx.effect(async () => { ... }, 'dsh-onebot.lifecycle');
}
```

更进一步也可以在 `Config` 上加校验，或在设置页 (`onebot-settings-remote` 的 `updateSettings`) 保存时拒绝这个组合，让用户在保存那一刻就知道。

---

未写成 issue 的观察：QQ 会话用的 `ask_user_question` 与宿主工具同名，注册在 agent 作用域上，预设已挂宿主工具时跳过 (`src/ask-tool.ts:255-263`)，这时 QQ 会话里用的是宿主版本 (不带超时)；是否会让 QQ 侧的提问等不到回答，没有在真实环境验证。
