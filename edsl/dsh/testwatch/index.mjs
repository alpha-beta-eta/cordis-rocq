// 测试看守: 从零用 EDSL 写的 dsh 插件. 程序写在 ../../racket/testwatch.rkt, 这里装的是 Racket 前端生成的 JS
// (../../out/racket/testwatch.js), 经适配层变成 Cordis 插件. 配置: dir (监视的目录, 也是命令的工作目录),
// command (命令与参数的列表).
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { testwatch } = require('../../out/racket/testwatch.js')

const plugin = toCordis(testwatch)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
// fork 线 (edsl/FREER.md 33.8) 的插件还带这些组件选项; 通用线上都是 undefined
export const optional = plugin.optional
export const patient = plugin.patient
export const serial = plugin.serial
export const resume = plugin.resume
export const Config = plugin.Config
