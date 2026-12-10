// dsh-pet#457 的核对: 插件把 ctx 关进模块级闭包, 停用 (dispose) 后再从闭包里读 inject 的服务, 会怎样?
// 用法 (WSL, 仓库根目录): node --no-warnings --import ./checker/register.mjs difftest/cordis/stale-ctx.mjs
import { Context, Service } from 'cordis'

const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const read = (ctx) => { try { return ctx.credentials.v } catch (e) { return `throws ${e?.message ?? e}` } }

const root = new Context()
await root.plugin((ctx) => { ctx.provide('credentials', { v: 'key-1' }) })
await sleep(10)

let firstCtx // 模块级, 跨启用存活, 对应 dsh-pet 的注册表里第一次的闭包
const pet = { inject: ['credentials'], apply(ctx) { if (!firstCtx) firstCtx = ctx } }

const f1 = root.plugin(pet)
await sleep(10)
console.log('enabled:          ', read(firstCtx))
await f1.dispose()
await sleep(10)
console.log('after dispose:    ', read(firstCtx))
const f2 = root.plugin(pet)
await sleep(10)
console.log('after re-enable:  ', read(firstCtx))
