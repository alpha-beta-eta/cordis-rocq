// dsh-plugin-wallpaper-engine 1.4.3 主行的 EDSL 改写 (edsl/PROTOTYPE.md 10.41). 程序写在 ../../racket/dsh.rkt
// (OCaml 版 ../../ocaml/dsh_plugins.ml), 这里装的是 Racket 前端生成的 JS, 经适配层变成 Cordis 插件.
// 业务逻辑原样取自发布包 (engine.cjs); 八个子包行与浏览器半侧仍由原插件的包提供.
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_wallpaper_engine } = require('../../out/racket/dsh.js')

const plugin = toCordis(edsl_wallpaper_engine)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
