// dsh-ops 0.5.5 宿主半侧的 EDSL 改写 (edsl/PROTOTYPE.md 10.27). 程序写在 ../../racket/dsh.rkt
// (OCaml 版 ../../ocaml/dsh_plugins.ml), 这里装的是 Racket 前端生成的 JS, 经适配层变成 Cordis 插件.
// 业务逻辑原样取自发布包 (engine.cjs); 浏览器半侧 (lib/client.js) 仍由原插件的包提供, 不在改写范围内.
// 图按平台生成 (edsl/PROTOTYPE.md 10.28): linux 是 dsh.js, win32 是 dsh.win32.js; 没有生成过的平台加载失败.
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const graphs = { linux: '../../out/racket/dsh.js', win32: '../../out/racket/dsh.win32.js' }
if (!graphs[process.platform]) throw new Error(`edsl-ops: no graph for platform ${process.platform}`)
const { edsl_ops } = require(graphs[process.platform])

const plugin = toCordis(edsl_ops)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
// fork 线 (edsl/FREER.md 33.8) 的插件还带这些组件选项 (resume 让核心给加载句柄); 通用线上都是 undefined
export const optional = plugin.optional
export const patient = plugin.patient
export const serial = plugin.serial
export const resume = plugin.resume

// 开关的 Config (edsl/PROTOTYPE.md 10.53). 原插件的 Config 是它自己的描述符 (vendor dsh-ops), loader 只对 Schemastery 的
// Config 认 volatile 字段, 所以原插件的开关改一个就整条重挂. 这里用宿主自带的 Schemastery 声明同样的可编辑字段
// (各模式一节与 global 的开关标 volatile), loader 于是只提交新值、发 loader/volatile-update, 适配层只重载读了变动那一节的
// 模式包装 (程序经外部读取 pluginConfig 读它们). discovery.enabled 在原插件里不可编辑, 这里不标 volatile;
// other.pwsh7Link 不给默认值, 没设时由引擎照原插件探测伴侣插件. Schemastery 从宿主进程的模块树里取, 取不到 (桩宿主的测试)
// 就不导出 Config, 配置读作缺席, 即全部开关为开.
function schemastery() {
  for (const from of [process.argv[1], import.meta.url]) {
    try { return createRequire(from ?? import.meta.url)('@deepseek-ai/schemastery') } catch {}
  }
  return null
}
function buildConfig(z) {
  const on = (description) => z.boolean().default(true).description(description).extra('volatile', true)
  const switches = (resident) => ({
    enabled: on('Apply this mode to its sessions.'),
    ...(resident ? { residentTools: on('Publish baseline file tools independently of dynamic loading.') } : {}),
    bash: on('Publish Bash for authorized sessions.'),
    hidePwsh: on('Hide the official Windows shell; off leaves it visible to the model.'),
    hideOfficialTools: on('Hide the official file tools this mode replaces (bundle switch must be on).'),
    dynamicTools: on('Publish the discovery entry to this mode (bundle switch must be on).'),
  })
  const section = (dict) => z.object(dict).default({})
  return z.object({
    global: section({
      bash: on('Bundle switch: allow presets to publish Bash.'),
      hidePwsh: on('Bundle switch: allow presets to hide the official Windows shell.'),
      hideOfficialTools: on('Bundle switch: allow presets to hide the official file tools.'),
      dynamicTools: on('Bundle switch: allow presets to publish the discovery entry.'),
    }),
    minimal: section(switches(false)),
    standard: section(switches(true)),
    ptc: section(switches(true)),
    'ops-ptc': section(switches(true)),
    cordis: section(switches(true)),
    discovery: section({ enabled: z.boolean().default(true) }),
    other: section({ pwsh7Link: z.boolean().description('With dsh-win-pwsh7, keep the host pwsh visible so the plugin can point it at pwsh 7.').extra('volatile', true) }),
  })
}
const z = schemastery()
const zz = z?.default ?? z
export const Config = zz ? buildConfig(zz) : undefined
