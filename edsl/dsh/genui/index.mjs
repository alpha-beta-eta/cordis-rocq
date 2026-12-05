// dsh-genui 0.3.4 宿主半侧的 EDSL 改写 (docs/EDSL.md 10.45). 程序写在 ../../racket/dsh.rkt
// (OCaml 版 ../../ocaml/dsh_plugins.ml), 这里装的是 Racket 前端生成的 JS, 经适配层变成 Cordis 插件.
// Config 取自原插件: 档位 (promptMode、promptEnabled、showPromptToggle) 是它的 volatile 字段, settings 按它找到并改写
// 这个条目, loader 按它判断"只改了 volatile 字段", 不重挂条目而发 loader/volatile-update.
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_genui } = require('../../out/racket/dsh.js')
const { load } = require('./engine.cjs')

const plugin = toCordis(edsl_genui)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
export const Config = (await load()).Config
