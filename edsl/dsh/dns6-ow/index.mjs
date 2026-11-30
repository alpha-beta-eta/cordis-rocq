// 改 dns 解析序的 EDSL 插件 (覆盖式写法, ipv6first (对照用)). 程序在 ../../racket/dsh.rkt, 装的是生成的 ../../out/racket/dsh.js.
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_dns6_ow } = require('../../out/racket/dsh.js')

const plugin = toCordis(edsl_dns6_ow)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
