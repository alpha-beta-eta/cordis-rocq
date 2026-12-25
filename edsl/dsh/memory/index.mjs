// dsh-prime-memory 0.26.72 宿主半侧的 EDSL 改写 (edsl/PROTOTYPE.md 10.48). 程序写在 ../../racket/dsh.rkt
// (OCaml 版 ../../ocaml/dsh_plugins.ml), 这里装的是 Racket 前端生成的 JS, 经适配层变成 Cordis 插件.
// Config 取自原插件: 缺省值、两个 volatile 节 (live、extMemory) 都按它; 设置页的自动表单由程序关掉 (同原插件).
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_prime_memory } = require('../../out/racket/dsh.js')
const { load } = require('./engine.cjs')

const plugin = toCordis(edsl_prime_memory)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
// fork 线 (edsl/FREER.md 33.8) 的插件还带这些组件选项 (resume 让核心给加载句柄); 通用线上都是 undefined
export const optional = plugin.optional
export const patient = plugin.patient
export const serial = plugin.serial
export const resume = plugin.resume
export const Config = (await load()).Config
