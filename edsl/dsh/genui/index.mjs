// dsh-genui 0.3.4 宿主半侧的 EDSL 改写 (edsl/PROTOTYPE.md 10.45). 程序写在 ../../racket/dsh.rkt
// (OCaml 版 ../../ocaml/dsh_plugins.ml), 这里装的是 Racket 前端生成的 JS, 经适配层变成 Cordis 插件.
// Config 取自原插件: 档位 (promptMode、promptEnabled、showPromptToggle) 是它的 volatile 字段, loader 按它判断"只改了
// volatile 字段", 不重挂条目而发 loader/volatile-update. 改写自己写的档位是外层的持久数据 (edsl/EDSL.md 20.6), 在条目配置的
// edslData 里, 经 fiber.update 写 (loader 收到 internal/commit 写回), 选过以后优先于那三个字段.
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis, keepData } = require('../../runtime/cordis.js')
const { edsl_genui } = require('../../out/racket/dsh.js')
const { load } = require('./engine.cjs')

const plugin = toCordis(edsl_genui)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
// fork 线 (edsl/FREER.md 33.8) 的插件还带这些组件选项 (resume 让核心给加载句柄); 通用线上都是 undefined
export const optional = plugin.optional
export const patient = plugin.patient
export const serial = plugin.serial
export const resume = plugin.resume
// keepData: loader 按这个 Config 简化后写回配置, 要把 edslData 留下 (runtime/cordis.js)
export const Config = keepData((await load()).Config)
