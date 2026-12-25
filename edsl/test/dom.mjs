// 用法 (WSL, 仓库根目录下, 先跑 check.sh 生成 out/): node --no-warnings --import ./edsl/register.mjs edsl/test/dom.mjs
// 客户端原语 (edsl/PROTOTYPE.md 10.60) 经适配层在真实的 Cordis 上: 生成的 badge 装上即挂徽标、监听器、监视器, 卸载全撤;
// 页面不满足时 fiber 失败, 不留东西. 假 DOM 与 test/dom.js 的同一种, 这里只留 badge 用到的.

import { createRequire } from 'node:module'
import assert from 'node:assert'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { badge } = require('../out/racket/examples.js')

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const turn = () => new Promise((r) => setImmediate(r))
const settle = async () => { for (let i = 0; i < 20; i++) await turn() }
import { STATES, FIBER_EVENT, gone, failure } from './gen.mjs' // 按代际的状态名与写法 (edsl/FREER.md 第 29 节)

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

function makePage(ids) {
  const ls = []
  const win = { addEventListener: (t, fn) => ls.push({ t, fn }), removeEventListener: (t, fn) => { const i = ls.findIndex((l) => l.t === t && l.fn === fn); if (i >= 0) ls.splice(i, 1) } }
  const els = new Map()
  const el = (tag) => ({ tag, attrs: {}, kids: [], parentNode: null, textContent: '',
    setAttribute(k, v) { this.attrs[k] = v }, getAttribute(k) { return this.attrs[k] ?? null },
    appendChild(c) { c.parentNode = this; this.kids.push(c); return c },
    removeChild(c) { this.kids.splice(this.kids.indexOf(c), 1); c.parentNode = null; return c } })
  for (const id of ids) els.set(`#${id}`, el('div'))
  const observers = new Set()
  globalThis.window = win
  globalThis.document = { querySelector: (s) => els.get(s) ?? null, createElement: el, addEventListener() {}, removeEventListener() {} }
  globalThis.MutationObserver = class { constructor(cb) { this.cb = cb } observe() { observers.add(this) } disconnect() { observers.delete(this) } }
  return { ls, els, observers }
}

await check('生成的 badge 在 Cordis 上: 装上即挂徽标、监听器、监视器; 卸载全撤', async () => {
  const pg = makePage(['toolbar', 'log'])
  const root = new Context()
  const f = root.plugin(toCordis(badge))
  await settle()
  assert.strictEqual(STATES[f.state], 'ACTIVE')
  assert.strictEqual(pg.els.get('#toolbar').kids.length, 1)
  assert.strictEqual(pg.ls.length, 1)
  assert.strictEqual(pg.observers.size, 1)
  pg.ls[0].fn({ key: 'q' })
  assert.strictEqual(pg.els.get('#toolbar').kids[0].textContent, 'q')
  f.dispose()
  await settle()
  assert.strictEqual(pg.els.get('#toolbar').kids.length, 0)
  assert.strictEqual(pg.ls.length, 0)
  assert.strictEqual(pg.observers.size, 0)
})

await check('页面没有 #log: fiber 失败, 徽标与监听器撤掉', async () => {
  const pg = makePage(['toolbar'])
  const root = new Context()
  const f = root.plugin(toCordis(badge))
  await settle()
  assert.strictEqual(STATES[f.state], 'FAILED')
  assert.strictEqual(pg.els.get('#toolbar').kids.length, 0)
  assert.strictEqual(pg.ls.length, 0)
})

delete globalThis.window; delete globalThis.document; delete globalThis.MutationObserver
out(`dom (Cordis): ${checks} checks passed`)
