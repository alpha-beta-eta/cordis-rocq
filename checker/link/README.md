# link：链接期检查

秩、`Covers` 和提供集合两两不相交，这三项要看整张组件表，插件作者一个人查不了（[LEDGER.md](../../docs/LEDGER.md) 第 2、7 节）。这里是宿主或插件市场在装插件时做的检查。增量的那一步照 `theories/OpenWorld.v` 的 `link_checked`。

| 函数（`link.mjs`） | 对应 | 查什么 |
|---|---|---|
| `checkIn(L)` | `CheckedIn L` 中要看整张表的部分 | 秩：`Above` 无环，给出一个秩（最长前驱链）；有环时给见证环，每一步写明是哪个键或哪次 spawn。`Covers`：两个提供集合不相交的组件在同一个键上的操作对，都在服务的 `G` 里。另查 spawn 出的组件在表里（`SpawnClosed`）、提供集合两两不相交 |
| `link(S, P)` | `link_checked` 与 `Compat` | P 自己过 `checkIn`；`cp_below`：P 的新组件不在 S 的组件之下（S 的组件既不依赖 P 提供的键，也不由 P spawn）；`cp_cov`：S 与 P 之间的操作对。都过了就是增量模式（`incremental`），秩取 `link_rank`：S 不变，P 的新组件为 RS + 1 + rP |

`cp_below` 不过时（新装的插件提供了已装插件在等的服务），增量证书给不出，这时对 S ++ P 整体重查秩（`rerank`）。定理只要求存在一个秩，所以重查通过就算通过，只是已装组件的秩会变。

各项的说明：
- **逐组件的两项。** `ProvOK` 和 `Bounded` 由 EDSL 分析器检查，这里只读它的结论：清单的 `local` 字段，`.analysis` 一行末尾的 `OK`。
- **提供集合两两不相交。** 它不在 `CheckedIn` 里：两个提供者同时装上，其中一个会 `EConflict` 失败，而合流定理已经排除了有失败的终态。但演算在插入时就拒绝，真实 Cordis 要到运行时 provide 才抛错（DESIGN.md 差异 c），所以照样报出来。在键卫生之下（EDSL 的导出名），冲突是值、按优先级选，这时用 `--conflicts warn`。
- **`Covers`。** 服务的 `G` 写在规格文件里，没写的键按全关系处理（EDSL 就是这样取的，`Covers` 按构造成立）。

## 运行

node 22，在 WSL 里运行：

```sh
node test.mjs                                   # 17 条测试，含 3000 张随机表：增量链接与整体重查结论一致，得到的秩合法
node cli.mjs check --conflicts warn ../../edsl/out/racket/dsh.ast        # EDSL 生成的整张表
node cli.mjs link state.json new.ast --out state.json                    # 在已检查的表上加新插件
node cli.mjs dsh                                # dsh 宿主自带的插件作 S，scan.mjs 扫到的真实插件逐个装上
```

清单的来源有四种：
- JSON 清单：`{ name, inject, optional, provide, spawn, ops, local }`；
- EDSL 的 `.ast`：插件头写明 `provide` 和 `export`，只有导出名进全局的图；逐组件检查的结论取旁边的 `.analysis`；
- `checker/scan.mjs` 的 `reports/scan.json`：`ctx.inject` 子 fiber 读的服务，记成插件 spawn 的子组件 `插件/inject` 的依赖；
- `checker/lib/host-graph.json`：dsh 宿主的服务图，按提供者插件归并。

scan 是 lint，有误报。核实过的更正放在 `dsh-overrides.json`，每条写明理由。

## 结果（2026-12-15）

- **EDSL：** examples、dsh、dsh.win32、guards、layers 都通过。唯一的诊断是 examples 里 `tools` 有两个导出者（`tools-host`、`tools-mirror`），与 `sym.rkt` 自己的链接期诊断相同。只读 `.analysis` 时，各模式包装私下提供的 `opsmode`、`opspart` 会被误当成冲突，所以要读 `.ast`。
- **dsh 宿主：** 自带 80 个插件，无环，秩的上界是 5。
- **28 个真实插件逐个装上：**
  - 27 个走增量通过。这里的"通过"只是秩与提供冲突的检查：scan 给出的清单没有操作、`local` 为空，逐组件的义务（`ProvOK`、`Bounded`）没有查，`Covers` 平凡通过，所以 `link_checked` 的前提 `CheckedIn` 并未建立；
  - 拒绝 1 个：`dsh-remote` 与 `ds-harness-remote` 都提供 `dshRemote`。`reports/pair-ds-harness-remote-dsh-remote.md` 早已用两种安装次序测出终态不同；链接期检查不用运行，就能在装第二个之前报出来。
  - 没有插件需要重排秩：真实插件都只依赖宿主的服务，不提供宿主插件在等的服务。
- **更正：** `dsh-image-gen` 起初被认为提供 `llm`、`tools`，形成自环，还与宿主冲突。核实后是 scan 的误报：bundle 里带着宿主的 `LlmRuntime` 和 tools 服务两个类，`super(ctx, "llm")` 被算成 provide，而插件从不装它们。已记入 `dsh-overrides.json`。
