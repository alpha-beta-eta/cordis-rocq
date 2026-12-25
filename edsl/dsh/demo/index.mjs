// 用 EDSL 写的演示插件. 程序写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),
// 这里装的是 Racket 前端生成的 JS (../../out/racket/dsh.js), 经适配层变成 Cordis 插件.
// 两条路由 (bare 登记) 和一个工具 (owned 登记), 用来在真实宿主上检查: 中途失败时已登记的路由撤销,
// 停用时全部撤销, webServer 重启时随之重新登记. 对照 checker 的 A 类见证 (先登记一批路由, 中途撞名就泄漏).
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_dsh_demo } = require('../../out/racket/dsh.js')

const plugin = toCordis(edsl_dsh_demo)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
// fork 线 (edsl/FREER.md 33.8) 的插件还带这些组件选项 (resume 让核心给加载句柄); 通用线上都是 undefined
export const optional = plugin.optional
export const patient = plugin.patient
export const serial = plugin.serial
export const resume = plugin.resume
export const Config = plugin.Config
