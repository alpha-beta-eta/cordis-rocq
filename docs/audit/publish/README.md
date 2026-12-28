# 公布规则会影响哪些真实插件 (PUBLISH.md 的 P5)

2026-12-28。问题：若 dsh 的贡献表也改成"只有 Active 的 fiber 的贡献对外可见" ([PUBLISH.md](../../extensions/PUBLISH.md))，现有的插件有哪些会受影响，又有多少会因此变好？

**结论。** 本地的 65 个插件里，明确受影响的有一个 (dsh-im)，轻微受影响的有一个 (dsh-ops)。收益同样很少：绝大多数插件的登记与 Active 之间没有别的代码能插进来，它们现在就几乎是一次公布的。所以**不写进** [SUGGESTIONS.md](../../SUGGESTIONS.md)，规则留在我们自己的运行时里。

## 1. 清单

| 写法 | 插件 | 位置 | 改了以后会怎样 |
|---|---|---|---|
| 登记之后，`apply` 还在等待 | `@xmanrui/dsh-im` 5.12.0 | `plugin-src/host/index.mjs:262`、`plugin-src/host/channels/shared/startup.mjs` | **变差。** 见第 2 节 |
| 同上 | dsh-ops 0.5.7 | `lib/discovery/controller.js:348` 至 `:362`；`lib/publication/native.js`、`ptc.js` 同样 | 轻微。登记系统提示的一节之后，要等已有的每个 agent 接好才算完成，这段时间里那一节不出现。工具不受影响：它们登记在已经 Active 的子 fiber 或 agent 的 fiber 上，因此会短暂地有工具而没有说明。只在有 agent 时重载才碰得到 |
| 同上，但等待里没有慢操作 | `@michengai/dsh-archive-manager` 1.4.1 | `lib/index.js` 的 `apply` | 没有实际影响，只多几个微任务 |
| 加载中调用自己刚登记的公开路由或工具 | 无 | | 5 个插件在加载中读宿主的端口或地址 (dsh-mobile-plugin、dsh-pocket、dsh-remote、dsh-remote-bridge；dsh-pet 由源码得出)，都是交给代理、子进程或文件以后再用，没有在加载中访问自己的路由 |
| 加载中查登记表 | 没有观察到 | | 源码里的查询几乎都在提示词的文本函数、事件处理或工具执行里，那时早已 Active。dsh-ops 登记替换工具后立即用 `tools.get` 核对 (`lib/publication/replacements.js:210`)，但登记在 agent 的 fiber 上；宿主宣布 agent 时它的作用域已经建好 |
| 卸载时查登记表 | dsh-ops 0.5.7 | `lib/publication/registrar.js:119` | 没有实际影响：查的是别人有没有同名的工具，并排除自己的 |
| 声明 `rewind` | 无 | | 只有我们的 fork 有它 |

dsh-ops 还有一处依赖通知：它靠 `tools/change` 重新决定要不要替换官方工具。所以宿主若改规则，必须像 P4 那样，在提交与离开时也发通知，否则它会停在旧的判断上。

登记在后、等待在前的异步 `apply` 不受影响：dsh-agent-compare 3.3.0、dsh-prime-memory 0.31.0、dsh-remote 1.6.7、dsh-vision-toolkit 0.1.54。dsh-qqbot 0.5.5 在登记路由之后要等网关启动，但路由登记在 `inject` 的子 fiber 上，子 fiber 自己先到 Active (PUBLISH.md 2.3 节)，也不受影响。

## 2. dsh-im：有意提前登记

它有 14 条渠道，每条渠道先登记管理路由，再等初始化，源码的注释写明了理由：

> Each channel mounts its management RPC before awaiting initialization. Start them together so a slow channel cannot leave later routes absent.

初始化完成以前，路由的应答是 `{ok: false, error: {code: '<渠道>-initializing', message: '……正在初始化，请稍后重新读取。'}}`。按公布规则，这段时间路由查不到，设置页得到的是"没有这个接口"，而不是"还在初始化"；并且最慢的一条渠道会挡住全部 21 条路由，正是注释里要避免的情形。

在桩宿主上，从第一条路由登记到 Active 是 36 至 51 ms，等的是读本地文件，连接平台不在其中。这是没有配置账号时的数字，配置了账号的没有测。

这说明公布规则不总是对的："已经登记、还没准备好"可以是作者有意表达的状态。若要改宿主，应当给这种写法留出路，例如把路由放进一个不等待的子 fiber，或者允许单份贡献声明提前公布。

另有一类登记不该套用这条规则：**守卫**。cc-safety-net 2.8.2 用 `tools.guard` 拦截危险的命令。守卫若在加载或卸载时隐藏，拦截就会晚一点开始、早一点结束。它限制别人，而不是供别人使用，早生效才是安全的一边。

## 3. 收益有多少

PUBLISH.md 第 0 节列了现在的三个问题，在这批插件上：

1. **会失败的加载造成冲突。** 默认配置下，没有一个登记过东西的 fiber 失败。而且 dsh 的登记表是先到先得，失败的加载占住名字时，别人的登记会当场报错，只过滤读取解决不了，要先改成多重集 (SUGGESTIONS.md 5.1 的第二条)。
2. **请求到达还没准备好的插件。** 48 个有登记的插件里，登记之后又过一轮事件循环仍在加载的只有 dsh-im，而它有意如此。在桩宿主上，其余的插件从登记到 Active 之间，请求没有机会进来。
3. **卸载时逐项消失。** 141 个 fiber 里，最长的是 dsh-cost-meter 1.9.104 的 38 至 69 ms，其余不到 14 ms。这是桩宿主上的时间，没有查证期间有没有请求能进来。

## 4. 办法与限度

- `run.mjs` 把每个插件在 cordis-check (`52d0617`) 的桩宿主上装一遍、卸一遍，`probe.mjs` 记下每次登记时 fiber 的状态，以及到 Active 为止还有多少个微任务，`count.mjs` 计数。宿主是 dsh 0.3.0-rc.4，Cordis 4.2.1。插件是 `D:\dsh-plugins` 里 65 个插件的最新版本。跑了三遍，计数相同：

  | 登记时 fiber 的状态 | 登记数 | 插件数 |
  |---|---|---|
  | LOADING | 732 | 48 |
  | ACTIVE | 319 (其中 dsh-mobile-plugin 310) | 6 |

- 登记之后还有没有等待，看微任务的个数：同步的 `apply` 是 1 或 2，更大的逐个读了源码。
- **桩的应答是立即的，且只用默认配置。** 配置了账号或打开了更多功能以后，可能有别的等待。
- 17 个插件没有登记。其中有的只有浏览器端；有的在桩宿主上没有装起来或配置不合格，对它们读了 `apply`：dsh-agent-teams、hindsight-coding-agents、dsh-codex-ui、dsh-mnemon、dsh-client-ui-web-ui-settings、cc-safety-net 的 `apply` 是同步的，dsh-vision-toolkit 见上。`@deepseek-harness-tui/dsh-tui` 0.20.2 的 `apply` 中间有一处等待 (`lib/types/dsh-adapter/plugin.js:3053`)，在它之前没有搜到对宿主的登记，但没有跑起来核实。
- 查登记表的写法是按 `tools.get`、`definitions` 等名字搜出来的，换个变量名就会漏掉。
- 没有看 dsh 自带的包。真要改宿主，得先把它们也数一遍。
