// 改 dns 解析序的 EDSL 插件 (覆盖式写法, ipv4first (对照用)). 程序在 ../../racket/dsh.rkt, 装的是生成的 ../../out/racket/dsh.js.
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_dns4_ow } = require('../../out/racket/dsh.js')

const plugin = toCordis(edsl_dns4_ow)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
// fork 线 (edsl/FREER.md 33.8) 的插件还带这些组件选项 (resume 让核心给加载句柄); 通用线上都是 undefined
export const optional = plugin.optional
export const patient = plugin.patient
export const serial = plugin.serial
export const resume = plugin.resume
export const Config = plugin.Config
