# xmanrui/dsh-im

- 包：@xmanrui/dsh-im 5.10.0
- 提交到：https://github.com/xmanrui/dsh-im/issues
- 最新核对 (2026-12-06)：npm 5.12.0；源码 xmanrui/dsh-im@ab17e1c (2026-12-05)

---

## Issue 1：加载插件时 WhatsApp 依赖在 process 上登记一个 `exit` 监听器，停用插件后不撤

> 最新版核对：仍存在 (npm 5.12.0，源码 ab17e1c)。

**现象**

宿主加载 dsh-im 的模块时，`process` 上多出一个 `exit` 监听器；在插件管理里停用 dsh-im 后它仍在，直到宿主进程退出。它在模块求值时登记，所以再启用不会再加 (不累积)。影响很小，提出来主要是因为没有用 WhatsApp 通道的用户也会被加载这部分代码。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上单独装 dsh-im (复现在 5.10.0 上做)，数 `process.listenerCount('exit')`：

```
装上前    2
装上后    3
停用后    3
再启用后  3
```

**原因**

WhatsApp 通道是静态导入的：`plugin-src/host/index.mjs:12` `import { apply as applyWhatsapp } from './channels/whatsapp/index.mjs'`，往下 `plugin-src/host/channels/whatsapp/production.mjs:15` 导入 `src/channels/whatsapp/whatsapp-web-session.mjs`，后者 (`:3-8`) 和 `src/channels/whatsapp/whatsapp-runtime.mjs:5-12` 都直接 `from '@whiskeysockets/baileys'`；`plugin-src/host/build.mjs` 把它们打进同一个 `lib/index.js`。于是打包产物在模块顶层创建了一个 pino logger，这是 Baileys 的默认 logger (5.12.0 `lib/index.js:617`，5.10.0 是 `:586`)：

```js
var Hye=At(Uye(),1),qS=(0,Hye.default)({timestamp:()=>`,"time":"${new Date().toJSON()}"`});
```

pino 的默认目标是写 stdout 的 SonicBoom 流，pino 会把它交给打包进来的 `on-exit-leak-free` 登记退出时的 flush，后者在 `process` 上加 `exit` 监听器 (`lib/index.js:57`，5.12.0 里是 `process.on(n,hme[n])`)。这条 logger 是模块级的，插件卸载时没有人结束这个流，所以监听器一直在。

**建议修法**

把 WhatsApp 通道的实现 (连同 Baileys) 拆成单独的 chunk，在通道真正启用时才 `await import(...)`，不放进主 bundle 的顶层。这样没启用 WhatsApp 的用户完全不会加载它，主 bundle 的求值也会快一些；启用了 WhatsApp 的用户仍会有这个监听器，但那时它确实在用。

---

未写成 issue 的观察：`approval/request` 与 `user-questions/request` 以 `{ global: true, prepend: true }` 登记 (`plugin-src/host/modern-harness-api.mjs:296-305`)，与同样这样登记的 @tencent-connect/dsh-qqbot 同装时，谁先处理取决于激活顺序；两边都先按会话归属判断再决定是否 `next()`，目前看不出实际后果。
