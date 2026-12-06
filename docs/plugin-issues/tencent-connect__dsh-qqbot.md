# tencent-connect/dsh-qqbot

- 包：@tencent-connect/dsh-qqbot 0.5.5
- 提交到：https://github.com/tencent-connect/dsh-qqbot/issues
- 最新核对 (2026-12-06)：npm 0.5.5；源码 tencent-connect/dsh-qqbot@bfd9a49 (2026-12-05，`package.json` 仍是 0.5.5，下面提到的改动尚未发布)

---

## Issue 1：QQ 问答通道时有时无：启动时常常装不上，第二次重载后又指向已销毁的会话管理器，停用后补丁也不还原

> 最新版核对：已在源码修复，尚未发布 (源码 bfd9a49 的 `src/features/question-channel.ts:145-149` 改为 `ctx.on('user-questions/request', …, { global: true, prepend: true })` 挂 waterfall answerer，不再替换 `userQuestions.ask`，也不探测服务；`uninstall()` 由 `src/gateway/bootstrap.ts:232` 的生命周期清理调用。npm 最新 0.5.5 仍是替换方法的写法)。

**现象**

QQ 会话里 agent 调 `ask_user_question` 时，问题应该以 QQ 文本加按钮的形式发到 QQ。实际表现取决于插件被加载了几次：

- 宿主启动后第一次加载：问题不经 QQ，QQ 用户看不到提问，agent 一直等回答；
- 插件重载一次 (停用再启用，或绑定凭据后的热重载)：正常；
- 再重载一次：又不经 QQ；
- 停用插件后：`userQuestions.ask` 仍是插件替换进去的那个函数。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，网络隔离，QQ 一侧用本地假网关) 上：私聊消息进来、宿主为它建 agent 后，以这个 agent 调 `userQuestions.ask`，看是否经 QQ 送出。

```
装上后                 userQuestions.ask 未替换；QQ 会话提问不经 QQ，10 秒内没有回答
重载 (停用再启用)       ask 换成 qqRoutedAsk；经 QQ，收到回答
再重载                  仍是 qqRoutedAsk (标记还在，新实例不装)；不经 QQ，10 秒内没有回答
停用                    socket 已关；userQuestions.ask 仍是 qqRoutedAsk
```

**原因**

`lib/features/question-channel.js:33-53`：

```js
install(ctx) {
  const uq = ctx.get('userQuestions');
  if (!uq || uq.__qqQuestionPatched)
    return;
  …
  this.origAsk = uq.ask.bind(uq);
  uq.ask = async function qqRoutedAsk(request) {
    const record = sessionId ? self.manager.findBySessionId(sessionId) : undefined;
    if (record) return self.askViaQQ(record, request);
    return self.origAsk(request);
  };
  Object.defineProperty(uq, '__qqQuestionPatched', { value: true, … });
}
```

由 `lib/gateway/bootstrap.js:110` 调用。三处叠在一起：

1. `userQuestions` 不在 `inject` 里 (`lib/index.js:7` 只有 `agents`)。宿主启动时 user-questions 往往还没激活，`ctx.get` 取不到就直接 return，之后服务出现也不会再装。
2. `uninstall()` (`:54`) 写好了，但全包没有任何地方调用它，所以补丁和 `__qqQuestionPatched` 标记在插件卸载后都留在服务实例上。
3. 下一次加载时新实例看到标记就跳过；留下的 `qqRoutedAsk` 闭包里的 `self.manager` 是上一个实例的、已经 `disposeAll()` 过的会话管理器，查不到新会话，于是全部落到 `origAsk`。

**建议修法**

审批通道 (`lib/features/approval-channel.js:64-73`) 已经用了不依赖服务存在、随 fiber 自动撤销的写法，注释里也说明了"一次性探测失败会让通道永久失效"。问答通道可以照同样的方式挂 `user-questions/request` 中间件，不再替换服务方法 (下面是示意，请求对象的形状以宿主的 `user-questions/request` 为准)：

```js
install(ctx) {
  const self = this;
  ctx.on('user-questions/request', (request, next) => {
    const record = self.manager.findBySessionId(request?.agent?.id);
    if (record) return self.askViaQQ(record, request);
    return next();
  }, { global: true, prepend: true });
}
```

pending 问题的清理 (`uninstall()` 里后半段) 放进 `ctx.effect(() => () => questionChannel.cancelAll())` 之类的清理里。

如果暂时要保留补丁，至少：把 `userQuestions` 改成以 `ctx.inject(['userQuestions'], …)` 子 fiber 装，并在里面 `scoped.effect(() => () => questionChannel.uninstall())`，让补丁的生命期与插件一致。

---

## Issue 2：某条绑定页路由登记失败一次后，前面的路由泄漏，插件在宿主重启前再也装不回去

> 最新版核对：已在源码修复，尚未发布 (源码 bfd9a49 不再登记 5 条 `/qqbot/im-qqbot/*` webServer 路由，绑定端点改由 `src/rpc-carrier.ts:70-118` 的 `registerPluginRpc` 在 `connection.fetch` 上登记一条 `/api/<endpoint>`，每个端点一个 `ctx.inject(['connection'], …)` 子 fiber、各登记一次并由 `scoped.effect` 撤销，没有"登记到一半"的情形。npm 最新 0.5.5 仍是 `lib/setup/bind-routes.js:64-93` 的数组写法)。

**现象**

5 条 `/qqbot/im-qqbot/*` 绑定页路由写在一个数组字面量里依次登记。只要第 k 条登记失败 (例如路径已被占用，`webServer.register` 抛 `duplicate exact route`)，前 k−1 条就没人撤销：插件停用后仍由旧实例应答；撤掉占用者再启用，插件会撞在自己留下的路由上，进入 FAILED，直到宿主重启。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，网络隔离) 上，用另一个插件先占住第 2 条路由 `/qqbot/im-qqbot/bind/refresh`：

1. 停用插件，另一个插件登记 `/qqbot/im-qqbot/bind/refresh`。
2. 启用插件，再停用。
3. 撤掉占位，再启用。

```
撞名后启用        webServer 子 fiber FAILED (duplicate exact route "/qqbot/im-qqbot/bind/refresh")
再停用后          /qqbot/im-qqbot/bind 仍登记，HTTP 200 {"phase":"failed",…} (旧实例在应答)
撤掉占位再启用    FAILED: duplicate exact route "/qqbot/im-qqbot/bind"
```

在第 2 步之后重启 webServer，泄漏的那条会随旧路由表消失，但失败的子 fiber 不会自己重跑，结果 5 条一条都不在，要再重启一次插件才恢复。

**原因**

`lib/setup/bind-routes.js:64-93`：

```js
const disposers = [
  webServer.register({ kind: 'exact', path: BIND_STATE_PATH, … }),
  webServer.register({ kind: 'exact', path: BIND_REFRESH_PATH, … }),
  // … 共 5 条
];
return () => { for (const dispose of disposers) dispose(); };
```

调用方 (`lib/setup/index.js:55`、`:81`) 在 `registerBindRoutes` 返回之后才 `scoped.effect(() => disposeRoutes)`；数组求值到一半抛错时，既没有返回值，也没有登记清理。

**建议修法**

把 `scoped` 传进来，每条在登记时就交给 fiber：

```js
export function registerBindRoutes(scoped, service, logger, options = {}) {
  const webServer = scoped.webServer;
  const routes = [
    { kind: 'exact', path: BIND_STATE_PATH, handler: … },
    // …
  ];
  for (const route of routes) {
    scoped.effect(() => webServer.register(route), `im-qqbot.bind-route ${route.path}`);
  }
}
```

---

## Issue 3：tools 服务换实例后 `qqbot_send_file` / `qqbot_describe_image` 工具消失，不会恢复

> 最新版核对：仍存在 (npm 0.5.5，源码 bfd9a49)。

**现象**

插件在启动时用 `ctx.get('tools')` 取一次 tools 服务登记工具，但 `tools` 不在 `inject` 里。tools 服务重启 (它依赖 systemPrompt，所以 systemPrompt 的配置变更也会触发) 之后，工具留在已经撤销的旧实例上，新实例上没有，插件不会重启也不会补登记。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5) 上，在插件管理里停用再启用 `tools` 条目：

```
装上后        qqbot_send_file 已登记 (1/1)
tools 重启后  0/1；插件 fiber 未重启 (epoch 不变)
```

**原因**

`src/media/send-file-tool.ts:77` 与 `:172`，`src/media/vision-tool.ts:279` 与 `:339` (0.5.5 打包产物里是 `lib/media/send-file-tool.js:31`、`:119`，`lib/media/vision-tool.js:228`、`:285`)，由 `src/gateway/bootstrap.ts:213`、`:216` 调用：

```ts
const tools = ctx.get('tools') as ToolsRegistryLike | undefined;
if (!tools?.register) {
  logger.warn('im-qqbot: tools 服务不可用，qqbot_send_file 工具未注册');
  return;
}
…
tools.register(definition);
```

**建议修法**

用 `ctx.inject(['tools'], …)` 子 fiber 登记工具，tools 每换一次实例就重新登记，tools 不在时只是这个子 fiber 停在 PENDING：

```js
ctx.inject(['tools'], (toolsCtx) => {
  toolsCtx.effect(() => toolsCtx.tools.register(definition));
});
```

---

未写成 issue 的观察：`approval/request` 以 `{ global: true, prepend: true }` 挂载，和其他也 prepend 审批的 IM 插件 (例如 @xmanrui/dsh-im) 同装时谁先接手取决于激活顺序，没有在真实宿主上验证具体后果。
