// 先打包 (node <edsl>/pack.mjs .), 再 node test.mjs. 测的就是要发布的那份 dist/
import { createHost, lifecycle } from './dist/testkit.mjs' // 要先于插件 import
import assert from 'node:assert'
import * as plugin from './dist/index.mjs'

// 装卸、重装、服务重启、服务晚到: 登记的都一样, 卸载不留东西
const { checks, registered } = await lifecycle(plugin, { services: ['tools', 'webServer'] })
assert.deepStrictEqual(registered, { tools: ['note_add', 'note_list'], routes: ['exact /notes'] })

// 插件自己的行为
const h = createHost({ services: ['tools', 'webServer'] })
const p = await h.install(plugin, { title: 'Shopping' })
await h.call('note_add', { text: 'milk' })
assert.strictEqual(await h.call('note_list'), '# Shopping\n1. milk')
await assert.rejects(h.call('note_add', {}), /non-empty string/)
await h.restart('webServer') // 页面重新登记, 笔记还在
assert.strictEqual((await h.request('/notes')).body, '# Shopping\n1. milk')
await p.update({ title: 7 }) // 配置类型不对: 失败, 什么也不登记
assert.strictEqual(p.state, 'FAILED')
assert.match(String(p.failure), /title must be string/)
assert.deepStrictEqual(h.registered(), {})
await h.close()

console.log(`${checks.length} lifecycle checks and the plugin's own tests passed`)
