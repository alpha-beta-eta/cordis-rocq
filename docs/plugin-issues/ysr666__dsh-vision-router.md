# ysr666/dsh-vision-router

- 包：dsh-vision-router 3.5.0
- 提交到：https://github.com/ysr666/dsh-vision-router/issues
- 最新核对 (2026-12-06)：npm 3.5.0；源码 ysr666/dsh-vision-router@8da5979 (2026-12-03)

---

## Issue 1：与 @anionex/dsh-vision-toolkit 有 8 个同名工具，同装时在 agent 里被对方悄悄遮住

> 最新版核对：仍存在 (npm 3.5.0，源码 8da5979；源码比 npm 3.5.0 多了些未发布的改动，工具名和 toolview 登记没变)。
> 已有相关 issue：#91 (closed，同装时 `tool.call.toolview` 在 priority 0 撞键、插件加载失败；#92 改用 `priority: -10` 修掉，并说明是有意保留本插件卡片的渲染优先)；PR #762 (merged，有意让 agent 作用域里别的插件的同名工具优先于本插件的全局工具)。两者说明维护者知道并接受与 toolkit 同名共存，本条要说的是同名本身带来的混淆，提交时宜引用这两处。
> 暂不提交：#92 与 PR #762 表明维护者有意让两者共存、让对方的 agent 内同名工具优先，提了多半按设计关闭。

**现象**

`@anionex/dsh-vision-toolkit` (https://github.com/Anionex/dsh-vision-toolkit) 也提供一组 `vision_*` 工具，其中 8 个与本插件同名：

```
vision_ground  vision_detect  vision_trace  vision_crop
vision_pixel_diff  vision_long_screenshot_ocr  vision_extract_foreground  vision_html_screenshot
```

两者同装时都能装上、都不报错。toolkit 在某个 agent 里激活后 (模型调用 `vision_toolkit_activate`，或加载它的 skill)，会在这个 agent 的作用域里登记同名工具，覆盖本插件的全局登记：模型在这个 agent 里调 `vision_ground` 等，执行的是 toolkit 的实现 (后端、参数说明都是另一套)，而用户看到的工具名完全一样，很难察觉换了实现。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5) 上复现：装上两者，建一个 agent `a1`，以 `a1` 的身份调用一次 `vision_toolkit_activate`。

```
                        全局 8 个同名工具   a1 里看得见的 vision 工具           a1 里的 vision_ground
装上后                  8/8 (本插件)        只有 vision_toolkit_activate         看不见 (本插件按名字在 agent 里隐藏了自己的)
a1 激活 toolkit 后      8/8 (本插件)        11 个 (toolkit 的 10 个 + activate)  toolkit 的定义
本插件停用后            0/8                 11 个                                toolkit 的
本插件再启用后          8/8                 11 个                                toolkit 的，全局仍另有本插件的
toolkit 停用后          8/8                 0 个                                 看不见
```

也就是说，同一个工具名在全局是本插件的，在 a1 里是 toolkit 的，取决于 toolkit 有没有在这个 agent 里激活过。

浏览器端读源码还有同样的问题 (未实际运行)：本插件以 `priority: -10` 为其中 7 个名字登记 `tool.call.toolview` (`src/lib/client.js:4394-4404,4924-4935`；打包产物 `lib/client.js:4394-4404,4902-4915`；这是 #92 为避开撞键有意选的)，toolkit 以默认 priority 0 登记同样的 key (toolkit `src/client/index.tsx:1596-1611`)。宿主的 slot 按 priority 升序取最低的那个渲染，所以同装时 toolkit 工具的结果也由本插件的卡片渲染，而两边的结果格式未必一致。

**原因**

工具名没有插件前缀。本插件的定义在 `src/index.js:3924` (`vision_ground`)、`:4006` (`vision_detect`)、`:4914` (`vision_trace`)、`:4076` (`vision_crop`)、`:4226` (`vision_pixel_diff`)、`:4684` (`vision_long_screenshot_ocr`)、`:4985` (`vision_extract_foreground`)、`:5026` (`vision_html_screenshot`) (npm 3.5.0 的 `index.js` 里分别是 3955、4037、4945、4107、4257、4715、5016、5057 行)；toolkit 的同名常量在其 `src/tools.ts:50-61`。宿主允许 agent 作用域登记与全局同名的工具 (作为局部覆盖)，所以这里不会报 duplicate，结果就是静默遮蔽。

**建议修法**

工具名加上本插件的前缀，例如 `dvr_ground`、`dvr_crop`……，客户端 `tool.call.toolview` 的 key 同步改名。若担心老会话或提示词里引用旧名，可以保留一个版本的过渡期，在旧名工具的描述里注明已改名。我们也向 toolkit 提了同样的建议；只要一方改名就不再相撞。

---

未写成 issue 的观察：本插件在进程级改了 `globalThis.fetch`、`child_process.execFile`，核对后它们都随插件 fiber 撤销 (`lib/fetch-wrapper-lifecycle.js:35-55`、`lib/tesseract-exec-compat.js:303-341`)，不算缺陷。对附件服务实例的 `imageLimits`/`normalizationPolicy` 改写 (`lib/dsh-contract-compat.js:153-160,301-314`) 停用后不还原，但它是对旧默认值的迁移，后果未核实。
