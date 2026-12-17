// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/persist.mjs
// 持久数据经适配层放到真实的 Cordis 上 (docs/PERSIST.md 3.4, docs/EDSL.md 第 20 节):
// - 生成的 counter、counter-view: 冷启动读默认值; 反应里 update-data 写进条目根的 config.edslData, Cordis 发 internal/commit
//   (宿主的 loader 据此写回磁盘), 默认的写即重启让根重新加载, 子孙读到新值;
// - 校验不过的写入丢掉, 写回原值什么也不做: 两者都不调 update, 根不重启;
// - 数据随配置走: 带着 edslData 装上即读到它; 存着的数据不合声明时按自动迁移 τ 恢复 (同名同类型留下).

import { createRequire } from 'node:module'
import assert from 'node:assert'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { I, toCordis, contributions } = require('../runtime/cordis.js')
const here = path.dirname(fileURLToPath(import.meta.url))
const P = require(path.join(here, '../out/racket/examples.js'))

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }
const names = (ctx) => (contributions(ctx, 'tools') ?? []).filter((c) => c.name).map((c) => c.name).sort()
function scene() {
  const root = new Context()
  root.on('internal/error', () => {})
  const commits = []
  root.on('internal/commit', (fiber, config) => { commits.push(config) })
  return { root, commits }
}

await check('生成的 counter: 冷启动读默认值, 反应里写即更新, 配置提交、子孙读到新值', async () => {
  const { root, commits } = scene()
  root.plugin(toCordis(P.tools_host))
  const fib = root.plugin(toCordis(P.counter))
  await sleep(40)
  assert.ok(names(root).includes('count'))
  root.emit('count/bump', { n: 4 })
  await sleep(60)
  assert.deepStrictEqual(fib.config.edslData, { count: 4, label: 'count', tags: ['demo'] })
  assert.deepStrictEqual(commits.map((c) => c.edslData.count), [4])
  assert.ok(names(root).includes('count'))
})

// 手写的根: 记下每次加载读到的数据, 反应里按事件写 label
function labeled() {
  const seen = []
  const plugin = {
    name: 'L', inject: [], local: [], optional: [], provide: [],
    data: { fields: [['label', 'string', 'a'], ['n', 'int', 0]] },
    body: function* () {
      const d = yield I.data()
      seen.push(d)
      yield I.on('set', function* (ev) { yield I.updateData({ [ev.field]: ev.value }) })
    },
  }
  return { plugin, seen }
}

await check('写一次重启一次; 类型不对的写入与写回原值都不重启、不提交', async () => {
  const { root, commits } = scene()
  const { plugin, seen } = labeled()
  root.plugin(toCordis(plugin))
  await sleep(30)
  assert.deepStrictEqual(seen, [{ label: 'a', n: 0 }])
  assert.ok(Object.isFrozen(seen[0]))
  root.emit('set', { field: 'label', value: 'b' })
  await sleep(40)
  assert.deepStrictEqual(seen.map((d) => d.label), ['a', 'b'])
  root.emit('set', { field: 'n', value: 'x' })
  await sleep(40)
  root.emit('set', { field: 'label', value: 'b' })
  await sleep(40)
  root.emit('set', { field: 'nope', value: 1 })
  await sleep(40)
  assert.strictEqual(seen.length, 2)
  assert.strictEqual(commits.length, 1)
})

await check('数据随配置走: 带着 edslData 装上即读到; 不合声明的按自动迁移恢复', async () => {
  const { root } = scene()
  const a = labeled(), b = labeled()
  root.plugin(toCordis(a.plugin), { edslData: { label: 'kept', n: 3 } })
  root.plugin(toCordis({ ...b.plugin, name: 'L2' }), { edslData: { label: 7, n: 5, gone: true } })
  await sleep(40)
  assert.deepStrictEqual(a.seen, [{ label: 'kept', n: 3 }])
  assert.deepStrictEqual(b.seen, [{ label: 'a', n: 5 }])
})

out(`${checks} checks`)
