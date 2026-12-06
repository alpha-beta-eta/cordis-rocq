# lhuans/dsh-genui

- 包：dsh-genui 0.3.4
- 提交到：https://github.com/lhuans/dsh-genui/issues
- 提交前：确认最新版是否仍有此问题 (审计用的是 0.3.4，2026-12-06)。

---

## Issue 1：与 @changfenhuang/dsh-genui 同装时，loader 条目 id 都是 `genui`，后装的那个悄悄取代先装的

**现象**

npm 上另有一个插件 `@changfenhuang/dsh-genui` (https://github.com/omdsh-dev/dsh-genui)，它的 bundle patch 也插入 `id: genui` 的条目。两个都装进同一个 profile 时，两次安装都成功，profile 的 bundles 里两个包都在，但补丁合成后只剩一个 `genui` 条目，属于后装的那个；先装的那个没有报错，也不出现。如果 dsh-genui 是先装的，用户会发现 GenUI 卡片提示突然没了，而插件管理里看不出原因。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现，两种次序都试过：

```
先装 dsh-genui 0.3.4，后装 @changfenhuang/dsh-genui 0.17.0
  条目 genui = @changfenhuang/dsh-genui
  dsh-genui 0.3.4：没有条目 (插件没有加载)，提示段 genui:cards 不在

先装 @changfenhuang/dsh-genui 0.17.0，后装 dsh-genui 0.3.4
  条目 genui = dsh-genui；提示段 genui:cards 在
  @changfenhuang/dsh-genui 的工具与路由都不在
```

两个包功能不同 (一个是卡片写作提示，一个是 ```dsh-ui 围栏 + `render_ui` 工具)，用户完全可能同时装。

**原因**

`cordis.patch.yml`：

```yaml
- insert:
    - id: genui
      name: dsh-genui
      config:
        sectionOrder: 80
        sectionName: genui:cards
```

`@changfenhuang/dsh-genui` 的 patch 是 `- insert: [{ id: genui, name: '@changfenhuang/dsh-genui' }]`。条目 id 是 profile 合成里的主键，第二次 `insert` 同一个 id 覆盖了第一次，没有冲突提示。

**建议修法**

条目 id 改成与包名一致，最不容易撞：

```yaml
- insert:
    - id: dsh-genui
      name: dsh-genui
      config:
        sectionOrder: 80
        sectionName: genui:cards
```

如果用户的设置 (例如提示档位) 是按条目 id `genui` 存的，换 id 时需要一次迁移，或在 README 里说明重装。我们也向 omdsh-dev/dsh-genui 提了同样的建议；只要一方改了就不再相撞，两边都改更稳妥。

---

## Issue 2：保存的提示档位与按钮显隐不生效，重启、重装后总是 standard、按钮总是显示

**现象**

在输入框旁的按钮里把 GenUI 提示档位改成 plus 或 off、或者把按钮隐藏，选择确实写进了条目配置 (`promptMode`、`promptEnabled`、`showPromptToggle`)；但宿主重启、插件重装、或 settings 服务重启之后，档位又回到 standard，按钮又显示出来。直接在 `cordis.yml` 里给条目写 `promptMode: off`、`promptEnabled: false` 也一样：装上后段仍在，档位是 standard。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现 (看提示段的长度区分档位，三档长度各不相同)：

```
装上后                         standard
POST mini                      段换成 mini；条目配置写入 promptMode: mini
settings 条目停用再启用          段退回 standard；GET 报 showPromptToggle: true
                               (条目配置里是 mini、false)
条目配置写 plus 后重装           standard
条目配置写 off、false 后重装     standard，段还在
```

照做：装上 dsh-genui，用输入框旁的按钮选 plus 并隐藏按钮；重启宿主，`GET /api/dsh-genui/prompt` 返回 `mode: "standard"`、`showPromptToggle: true`。

**原因**

Config 把这三个字段标成了 volatile (`lib/index.js:6421-6425`)：

```js
promptEnabled: z.boolean().default(true).extra("volatile", true),
promptMode: PromptModeSchema.extra("volatile", true),
showPromptToggle: z.boolean().default(true).extra("volatile", true)
```

当前 dsh 对 volatile 字段交给 `apply` 的不是值本身，而是一个可以 `.get()` 的引用 (这样热更新不必重挂插件)。插件直接拿这个引用做判断：

- `lib/index.js:6495-6497` 把 `config.promptMode`、`config.promptEnabled !== false`、`config.showPromptToggle` 原样传给 `openPromptSettings`；
- `:6192-6194` 里 `isGenuiPromptMode(options.configMode)` 对一个对象恒为假，`options.configEnabled` 是 `引用 !== false`，恒为真，`showPromptToggle` 同理；
- `:6214` 的 `resolvePromptMode(settings.get(), ...)` 于是总是回落到 `DEFAULT_PROMPT_MODE`，也就是 standard (`:6151-6153`)。

`:6470` 的 `let showPromptToggle = config.showPromptToggle !== false` 也是同样的原因恒为真。另外，`:6488-6491` 在 settings 服务还没到时无条件先设成 standard，同样不看配置。

**建议修法**

读这三个字段时先取值；因为是 volatile，最好在用的时候再读，这样面板热更新后不重挂也能读到新值：

```js
const read = (value) =>
  value !== null && typeof value === "object" && typeof value.get === "function" ? value.get() : value;

const configMode = () => read(config.promptMode);
const configEnabled = () => read(config.promptEnabled) !== false;
const configShowPromptToggle = () => read(config.showPromptToggle) !== false;

// openPromptSettings 的 get 改成每次调用时读
get: () => ({
  mode: isGenuiPromptMode(configMode()) ? configMode() : void 0,
  enabled: configEnabled(),
  showPromptToggle: configShowPromptToggle(),
}),
```

`:6489` 的初值也可以改成 `resolvePromptMode({ mode: configMode(), enabled: configEnabled() })`，让 settings 不在时也尊重条目配置。
