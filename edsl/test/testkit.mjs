// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/testkit.mjs
// 测试工具 (runtime/testkit.js) 自己的测试: 手写的坏 Cordis 插件, lifecycle 与 close 要一个个查出来; 好的要放过.
import { createRequire } from 'node:module'
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
const { createHost, lifecycle } = createRequire(import.meta.url)('../runtime/testkit.js')
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const tool = (name) => ({ name, execute: async () => name })
const good = { name: 'good', inject: ['tools'], apply(ctx) { ctx.effect(() => ctx.tools.register(tool('a'))) } }
const { checks, registered } = await lifecycle(good, { services: ['tools'] })
assert.deepStrictEqual(registered, { tools: ['a'] })
assert.strictEqual(checks.length, 4)
out('ok - 好的插件通过')

// 登记了不撤: 卸载以后表里还有
await assert.rejects(lifecycle({ ...good, apply(ctx) { ctx.tools.register(tool('a')) } }, { services: ['tools'] }), /install, dispose, install again: registrations left behind/)
out('ok - 查出登记没撤')

// 没声明依赖, 启动时碰巧在就用: 服务重启以后工具没了, 或者晚到时根本不登记
const lucky = { name: 'lucky', apply(ctx) { const t = ctx.get('tools'); if (t) ctx.effect(() => t.register(tool('a'))) } }
await assert.rejects(lifecycle(lucky, { services: ['tools'] }), /services arrive after the plugin: .*registrations differ/)
out('ok - 查出结果取决于启动时服务在不在')

// 绕开运行时开的监视器
let w
await assert.rejects(lifecycle({ ...good, apply(ctx) { good.apply(ctx); w = fs.watch(os.tmpdir()) } }, { services: ['tools'] }), /still open in this process/)
w.close(); await new Promise((r) => setTimeout(r, 50))
out('ok - 查出没关的文件监视器')

// 装不上; 缺服务时不算装好
await assert.rejects(lifecycle({ ...good, apply() { throw new Error('boom') } }, { services: ['tools'] }), /failed fibers[^]*boom/)
await assert.rejects(lifecycle(good, { services: ['webServer'] }), /the plugin is PENDING/)
out('ok - 查出失败与缺服务')

// 自己写的桩; 没有桩的服务要报出来
const h = createHost()
assert.throws(() => createHost({ services: ['llm'] }), /no stub for service llm/)
const seen = new Map()
h.stub('notes', { add: (k) => { seen.set(k, 1); return () => seen.delete(k) } }, { notes: seen })
await h.start('notes')
await h.install({ name: 'n', inject: ['notes'], apply(ctx) { ctx.effect(() => ctx.notes.add('x')) } })
assert.deepStrictEqual(h.registered(), { notes: ['x'] })
await h.close()
out('ok - 自己写的桩')
process.exit(0)
