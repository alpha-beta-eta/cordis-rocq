# omdsh-dev/dsh-genui

- 包：@changfenhuang/dsh-genui 0.17.0
- 提交到：https://github.com/omdsh-dev/dsh-genui/issues
- 最新核对 (2026-12-06)：npm 0.17.0；源码 omdsh-dev/dsh-genui@dbc4d87 (2026-12-03)

---

## Issue 1：与 npm 上另一个 dsh-genui (lhuans/dsh-genui) 同装时，loader 条目 id 都是 `genui`，后装的那个悄悄取代先装的

> 最新版核对：仍存在 (npm 0.17.0，源码 dbc4d87；两边的 `cordis.patch.yml` 都还是 `id: genui`，lhuans/dsh-genui 那边也没改)。
> 已提交：https://github.com/omdsh-dev/dsh-genui/issues/490 (2026-12-06)。
>
> 回复 (2026-12-28 核对)：12-14 关闭。lhuans/dsh-genui 0.3.5 已改名，本仓库保留 `id: genui`；维护者按两种次序安装复测，两个条目都在。

**现象**

npm 上另有一个同名思路的插件 `dsh-genui` (https://github.com/lhuans/dsh-genui)，它的 bundle patch 也插入 `id: genui` 的条目。两个都装进同一个 profile 时，两次安装都成功，profile 的 bundles 里两个包都在，但补丁合成后只剩一个 `genui` 条目，属于后装的那个；先装的那个没有报错，也不出现，用户很难看出为什么它不工作。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现，两种次序都试过：

```
先装 dsh-genui 0.3.4，后装 @changfenhuang/dsh-genui 0.17.0
  条目 genui = @changfenhuang/dsh-genui
  提示段 genui:reference、genui:fence；工具 render_ui；资源路由在
  dsh-genui 0.3.4：没有条目，提示段 genui:cards 不在

先装 @changfenhuang/dsh-genui 0.17.0，后装 dsh-genui 0.3.4
  条目 genui = dsh-genui；提示段 genui:cards
  @changfenhuang/dsh-genui 的 render_ui 工具与资源路由都不在
```

两个包功能不同 (一个是 ```dsh-ui 围栏 + `render_ui`，一个是卡片提示)，用户完全可能同时装。

**原因**

`cordis.patch.yml`：

```yaml
- insert:
    - id: genui
      name: '@changfenhuang/dsh-genui'
```

而 lhuans/dsh-genui 的 `cordis.patch.yml` 是：

```yaml
- insert:
    - id: genui
      name: dsh-genui
      config: ...
```

条目 id 是 profile 合成里的主键，第二次 `insert` 同一个 id 覆盖了第一次，没有冲突提示。

**建议修法**

把条目 id 换成能区分作者的名字，例如：

```yaml
- insert:
    - id: changfenhuang-genui
      name: '@changfenhuang/dsh-genui'
```

如果已有用户的设置或别处按条目 id `genui` 引用这个插件，换 id 时需要一次迁移 (或在 README 里说明重装)。我们也会向 lhuans/dsh-genui 提同样的建议 (例如改成 `dsh-genui`)；只要一方改了就不再相撞，两边都改更稳妥。

---

未写成 issue 的观察：`llm/stream` 以 `{ global: true }` 包装并在只有 reasoning 时把 finish 改写成 `EMPTY_RESPONSE` (`src/plugin/fence-feedback.ts:364-420,687-692`)，与别的 `llm/stream` 包装者 (例如 dsh-cost-meter) 相遇时结果依赖次序；核对 dsh-cost-meter 1.9.85 的计费包装，它只透传数据块并读 usage，没有找到具体的错误后果，所以不单独提。
