// 改 dns 解析序的 EDSL 插件 (层写法, 优先级 1). 程序在 ../../racket/dsh.rkt, 装的是生成的 ../../out/racket/dsh.js.
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_dns6 } = require('../../out/racket/dsh.js')

const plugin = toCordis(edsl_dns6)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
