// dsh-ops 0.5.5 宿主半侧的 EDSL 改写 (docs/EDSL.md 10.27). 程序写在 ../../racket/dsh.rkt
// (OCaml 版 ../../ocaml/dsh_plugins.ml), 这里装的是 Racket 前端生成的 JS, 经适配层变成 Cordis 插件.
// 业务逻辑原样取自发布包 (engine.cjs); 浏览器半侧 (lib/client.js) 仍由原插件的包提供, 不在改写范围内.
// 图按平台生成 (docs/EDSL.md 10.28): linux 是 dsh.js, win32 是 dsh.win32.js; 没有生成过的平台加载失败.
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
