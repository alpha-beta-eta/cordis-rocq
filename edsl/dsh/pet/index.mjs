// dsh-pet 0.4.9 的 EDSL 改写. 程序写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),
// 这里装的是 Racket 前端生成的 JS (../../out/racket/dsh.js), 经适配层变成 Cordis 插件.
//
// 业务逻辑是原插件随包发布的 TypeScript 源码 (engine.cjs); 程序照 src/host/index.ts 的 apply 写生命周期:
//   core 资源 (各工厂, 内置语音实现, 模块级设定; 路由, 监听, 命令在只记录的假 ctx 上记下), petApi7340 (provide),
//   路由, 3 个会话监听, 3 个斜杠命令 (端口), 轮询 (资源), 外部读取"有没有图形显示"之后的桌面 Helper (资源).
// 与原插件的差别都在生命周期上 (edsl/PROTOTYPE.md 10.21).
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_pet } = require('../../out/racket/dsh.js')

const plugin = toCordis(edsl_pet)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
// fork 线 (edsl/FREER.md 33.8) 的插件还带这些组件选项 (resume 让核心给加载句柄); 通用线上都是 undefined
export const optional = plugin.optional
export const patient = plugin.patient
export const serial = plugin.serial
export const resume = plugin.resume
export const Config = plugin.Config
