// @tencent-connect/dsh-qqbot 0.5.5 宿主半侧的 EDSL 改写 (edsl/PROTOTYPE.md 10.47). 程序写在 ../../racket/dsh.rkt
// (OCaml 版 ../../ocaml/dsh_plugins.ml), 这里装的是 Racket 前端生成的 JS, 经适配层变成 Cordis 插件.
// Config 取自原插件: 设置页按它生成表单; 外层的资源用同一个 schema 补全条目配置的缺省值再交给原插件的 apply.
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_qqbot } = require('../../out/racket/dsh.js')
const { load } = require('./engine.cjs')

const plugin = toCordis(edsl_qqbot)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
// fork 线 (edsl/FREER.md 33.8) 的插件还带这些组件选项 (resume 让核心给加载句柄); 通用线上都是 undefined
export const optional = plugin.optional
export const patient = plugin.patient
export const serial = plugin.serial
export const resume = plugin.resume
export const Config = (await load()).Config
