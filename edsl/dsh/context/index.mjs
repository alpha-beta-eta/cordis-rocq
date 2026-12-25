// dsh-context 0.87.1 宿主半侧的 EDSL 改写 (edsl/PROTOTYPE.md 10.26). 程序写在 ../../racket/dsh.rkt
// (OCaml 版 ../../ocaml/dsh_plugins.ml), 这里装的是 Racket 前端生成的 JS, 经适配层变成 Cordis 插件.
// 业务逻辑原样取自发布包 (engine.cjs); 浏览器半侧 (lib/client.js) 仍由原插件的包提供, 不在改写范围内.
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_context } = require('../../out/racket/dsh.js')

const plugin = toCordis(edsl_context)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
