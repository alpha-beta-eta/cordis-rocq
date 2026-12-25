// dsh-onebot-qq 0.11.0 主条目的 EDSL 改写 (edsl/PROTOTYPE.md 10.43). 程序写在 ../../racket/dsh.rkt
// (OCaml 版 ../../ocaml/dsh_plugins.ml), 这里装的是 Racket 前端生成的 JS, 经适配层变成 Cordis 插件.
// 业务逻辑原样取自发布包 (engine.cjs); 设置页那一行 (onebot-settings-remote) 仍由原插件的包提供.
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_onebot_qq } = require('../../out/racket/dsh.js')

const plugin = toCordis(edsl_onebot_qq)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
