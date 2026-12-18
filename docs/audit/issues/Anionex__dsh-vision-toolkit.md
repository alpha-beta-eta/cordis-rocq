# Anionex/dsh-vision-toolkit

- 包：@anionex/dsh-vision-toolkit 0.1.54
- 提交到：https://github.com/Anionex/dsh-vision-toolkit/issues
- 最新核对 (2026-12-06)：npm 0.1.54；源码 Anionex/dsh-vision-toolkit@1490743 (2026-11-29)

---

## Issue 1：与 dsh-vision-router 有 8 个同名工具，激活后在 agent 里悄悄遮住对方的全局工具

> 最新版核对：仍存在 (npm 0.1.54，源码 1490743)。
> 已有相关 issue：本仓库没有；router 仓库的 ysr666/dsh-vision-router#91 (closed) 是同一对插件在 `tool.call.toolview` 上撞键导致加载失败，router 在 #92 改用 `priority: -10` 修掉，下文浏览器端的遮蔽就是这样来的。
> 最新版复现：0.1.54 与 router 3.5.0 仍是 npm 最新版，2026-12-06 在 dsh 0.2.2-rc.5 上重跑，结果与下表逐行相同。
> 已提交：https://github.com/Anionex/dsh-vision-toolkit/issues/208 (2026-12-06)。
>
> 回复 (2026-12-07 核对)：开着，无回复。

**现象**

`dsh-vision-router` (https://github.com/ysr666/dsh-vision-router) 也在全局登记一组 `vision_*` 工具，其中 8 个与本插件同名：

```
vision_ground  vision_detect  vision_trace  vision_crop
vision_pixel_diff  vision_long_screenshot_ocr  vision_extract_foreground  vision_html_screenshot
```

两者同装时都能装上、都不报错。本插件在某个 agent 里激活后，在这个 agent 的作用域登记这些名字，覆盖 router 的全局登记：同一个工具名，在激活过的 agent 里是本插件的实现，在别处是 router 的实现。两边是不同的实现，用户看到的工具名却一样，出了问题很难判断是哪一个插件在执行。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5) 上复现 (本插件 0.1.54、router 3.5.0，都是当前最新版)：装上两者，建一个 agent `a1`，以 `a1` 的身份调用一次 `vision_toolkit_activate`。

```
                        全局 8 个同名工具   a1 里看得见的 vision 工具           a1 里的 vision_ground
装上后                  8/8 (router)        只有 vision_toolkit_activate         看不见 (router 在 agent 里隐藏了自己的)
a1 激活本插件后         8/8 (router)        11 个 (本插件的 10 个 + activate)    本插件的定义
router 停用后           0/8                 11 个                                本插件的
router 再启用后         8/8                 11 个                                本插件的，全局仍另有 router 的
本插件停用后            8/8                 0 个                                 看不见
```

浏览器端读源码还有同样的问题 (未实际运行)：本插件以默认 priority 0 为这些名字登记 `tool.call.toolview` (`src/client/index.tsx:1596-1611`；打包产物 `lib/client.js:1229-1245`)，router 以 `priority: -10` 为其中 7 个登记同样的 key (router 为避开两者撞键在 ysr666/dsh-vision-router#92 里这样改的)。宿主的 slot 按 priority 升序取最低的那个渲染，所以同装时本插件工具的结果由 router 的卡片渲染，本插件的 `GroundView`、`TraceView` 等不会出现，而两边的结果格式未必一致。

**原因**

工具名没有插件前缀：`src/tools.ts:50-61` 的 `VISION_TOOL_NAMES`。激活时 `src/exposure.ts:249-251` 逐个 `agent.ctx.tools.register(definition)`；宿主允许 agent 作用域登记与全局同名的工具 (作为局部覆盖)，所以不会报 duplicate，结果就是静默遮蔽。

**建议修法**

工具名加上本插件的前缀，例如 `vtk_ground`、`vtk_crop`……，`VISION_TOOL_NAMES`、skill 文本与客户端 `tool.call.toolview` 的 key 同步改。由于名字集中在 `VISION_TOOL_NAMES` 一处，改动面应当不大。若担心旧会话引用旧名，可以保留一个版本的过渡期。我们也向 router 提了同样的建议；只要一方改名就不再相撞。

---

未写成 issue 的观察：自更新路径在 `apply-update` 后 `SIGTERM` 自身进程并由 detached 助手重启 (`lib/plugin-update.js:918-944`)，带锁、备份与回滚，核对后没有找到具体缺陷 (源码在 `src/plugin-update.ts`)。
