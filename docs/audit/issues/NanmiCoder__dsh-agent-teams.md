# NanmiCoder/dsh-agent-teams

- 包：@nanmicoder/dsh-agent-teams 0.1.32
- 提交到：https://github.com/NanmiCoder/dsh-agent-teams/issues
- 最新核对 (2026-12-06)：npm 0.1.32；源码 NanmiCoder/dsh-agent-teams@354129c (2026-12-01)

---

## Issue 1：webServer 重启后，团队活动面板的 4 条路由不再登记，面板一直 404，直到重载插件

> 最新版核对：仍存在 (npm 0.1.32，源码 354129c)。

**现象**

读源码发现，未实际运行。活动面板的 4 条路由 (`/plugins/dsh-agent-teams/state`、`/halt`、`/plan`、`/assets`，`src/index.ts:269,290,345,497`；打包产物 `lib/index.js:184,204,260,421`) 只登记一次。之后只要 webServer 服务被重建 (例如改了 web 服务的配置、或它依赖的服务重启)，旧实例连同路由一起消失，新的 webServer 实例上没有这些路由，插件也不会再登记，浏览器端的团队面板轮询一直拿到 404；只有停用再启用 agent-teams，或重启宿主才恢复。同理，`workspaceRegistry` 重建后，路由处理器里用的仍是旧的 registry 实例。

**复现**

1. 在 web profile 下装上 agent-teams，建一个团队，确认活动面板有数据 (`GET /plugins/dsh-agent-teams/state` 200)。
2. 让 webServer 重建一次 (改一项 web 服务配置并保存，或停用再启用 webServer 依赖的条目)。
3. 再访问 `/plugins/dsh-agent-teams/state`：按源码应为 404，面板不再更新。

**原因**

`src/index.ts:255-267` (打包产物 `lib/index.js:169-182`)：

```ts
let webRegistered = false
const registerWebSurface = (): void => {
  if (webRegistered) return
  const rawWebServer = (ctx.get(WEB_SERVER_KEYS[0]) ?? ctx.get(WEB_SERVER_KEYS[1])) as WebRouteHost | undefined
  const workspaceRegistry = (ctx.get(WORKSPACE_KEYS[0]) ?? ctx.get(WORKSPACE_KEYS[1])) as WorkspaceRegistry | undefined
  if (rawWebServer === undefined || workspaceRegistry === undefined) return
  const webServer = authenticatedWebRoutes(rawWebServer, () => ctx.get('connection') as BrowserRequestGate | undefined)
  webRegistered = true
  ...
  ctx.effect(() => webServer.register({ ... }), 'agent-teams: activity route')
  ...
```

以及 `src/index.ts:529-535` (打包产物 `lib/index.js:455-460`)：

```ts
registerWebSurface()
ctx.on('internal/service', (name) => {
  if (WEB_SERVER_KEYS.includes(name as (typeof WEB_SERVER_KEYS)[number])
    || WORKSPACE_KEYS.includes(name as (typeof WORKSPACE_KEYS)[number])) {
    registerWebSurface()
  }
})
```

`webRegistered` 置为 `true` 之后从不复位，所以 webServer 换了新实例时，`internal/service` 事件虽然到了，`registerWebSurface()` 也直接返回。路由的 effect 挂在插件根 fiber 上，与 webServer 的生命周期无关。

**建议修法**

用一个依赖两者的子 fiber 登记路由，服务重建时 Cordis 会自动撤掉旧的、在新实例上重登，也就不需要 `internal/service` 监听和 `webRegistered` 标志了。如果需要兼容两个服务键名，可以按当前宿主选定的键名去 inject：

```js
const webKey = WEB_SERVER_KEYS.find(k => ctx.get(k) !== undefined) ?? WEB_SERVER_KEYS[0]
const wsKey = WORKSPACE_KEYS.find(k => ctx.get(k) !== undefined) ?? WORKSPACE_KEYS[0]
ctx.inject([webKey, wsKey], (scope) => {
    const webServer = authenticatedWebRoutes(scope[webKey], () => scope.get('connection'))
    const workspaceRegistry = scope[wsKey]
    scope.effect(() => webServer.register({
        kind: 'exact',
        path: '/plugins/dsh-agent-teams/state',
        handler: async (req, res) => { /* 用 workspaceRegistry ... */ },
    }), 'agent-teams: activity route')
    // 其余 3 条同样挂在 scope 上
})
```

headless profile 里没有 webServer 时，这个子 fiber 只是等着，不会阻塞插件启动，与现在"没有 web 就只提供工具"的行为一致。

---

未写成 issue 的观察：成员 agent 上登记的提示段 `deployment:persona-prefix` (`src/members.ts:731-735`) 是宿主为 per-agent 覆盖预留的名字，宿主注释明说可这样用；dsh-mnemon 也用同名段，但只用在它自己派生的子 agent 上，没有找到两者落在同一个 agent 上的路径，所以不提。
