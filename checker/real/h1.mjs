// h1.sh 的判定: 每个场景在未修改的宿主上应残留路由, 在只含 H1 的宿主上不残留, 且再启用正常、换成新处理器.
// 对照不成立或缺输出是"无结论". 退出码: 全部符合为 0, 否则为 1.
import fs from 'node:fs'

const cache = {}
const out = n => cache[n] ??= JSON.parse(fs.readFileSync(`/tmp/cordis-real-h1-${n}/out.json`, 'utf8'))
const at = (n, op, label) => {
  const e = out(n).find(e => e.op === op && e.label === label)
  if (!e) throw new Error(`no ${op} "${label}"`)
  return e
}
const need = (ok, why) => { if (!ok) throw new Error(why) }
const failed = e => e.fibers.some(f => f.includes('FAILED'))
const http = (n, label) => out(n).filter(e => e.op === 'routes' && e.label === label).reduce((s, e) => s + e.http + e.upgrades, 0)

// 撞名: 两个宿主上启动都要失败; 看第一条路由停用后还在不在, 撤掉占位后能不能装回去
const collide = n => {
  need(at(n, 'route', '装上后').registered && !at(n, 'route', '停用后').registered, 'control: a plain disable should remove the route')
  need(failed(at(n, 'fibers', '撞名后启用')), 'control: the collision should make startup fail')
  const left = at(n, 'route', '再停用后').registered, again = at(n, 'fibers', '撤掉占位再启用')
  return { left: left ? 1 : 0, status: at(n, 'get', '再停用后').status, again: failed(again) ? 'fails' : at(n, 'route', '撤掉占位再启用').handler !== at(n, 'route', '装上后').handler ? 'new handler' : 'old handler' }
}
const checks = {
  whale: collide, dshmarket: collide, 'dsh-remote': collide, workbuddy: collide, qqbot: collide,
  'windows-mcp': n => {
    const h = l => at(n, 'route', l)
    need(h('装上后').registered, 'control: route after install')
    return { left: h('停用后').registered ? 1 : 0, status: at(n, 'get', '停用后').status, again: h('再启用后').handler === h('装上后').handler ? 'old handler' : 'new handler' }
  },
  mobile: n => {
    need(http(n, '装上后') > 286, 'control: routes after install')
    const h = l => at(n, 'route', l).handler
    return { left: http(n, '停用后'), status: at(n, 'get', '停用后').status, again: h('再启用后') === h('装上后') ? 'old handler' : 'new handler' }
  },
  'free-search': n => {
    need(http(n, 'disabled') === 0, 'control: a plain disable should remove the routes')
    need(at(n, 'fibers', 'fault enable').fibers.some(f => f.includes('injected register failure')), 'control: the injected error should fail startup')
    const h = l => at(n, 'route', l).handler, left = http(n, 'disabled again')
    need(!failed(at(n, 'fibers', 're-enabled')), 'control: re-enabling should report no error')
    return { left, status: at(n, 'get', 'disabled again').status, again: h('re-enabled') === h('fault enable') ? 'old handler' : 'new handler' }
  },
  'whale-tap': n => {
    need(http(n, 'installed') === 26 && http(n, 'disabled') === 0, 'control: 26 routes, all removed by a plain disable')
    need(at(n, 'fibers', 'fault enable').fibers.some(f => f.includes('injected tapIndex failure')), 'control: the injected error should fail startup')
    return { left: http(n, 'disabled again'), status: '-', again: '-' }
  },
}
const expectLeft = { mobile: 288, 'whale-tap': 26 }
let ok = 0
for (const [n, check] of Object.entries(checks)) {
  const r = {}
  let verdict
  try {
    for (const h of ['base', 'h1']) r[h] = check(`${h}-${n}`)
    const leaks = r.base.left === (expectLeft[n] ?? 1) && r.base.status !== 404 && ['fails', 'old handler', '-'].includes(r.base.again)
    const clean = r.h1.left === 0 && [404, '-'].includes(r.h1.status) && ['new handler', '-'].includes(r.h1.again)
    verdict = leaks && clean ? 'as expected' : 'UNEXPECTED'
  } catch (e) { verdict = `INCONCLUSIVE (${e.code ?? e.message})` }
  if (verdict === 'as expected') ok++
  const show = x => x ? `left ${x.left}, HTTP ${x.status}, then ${x.again}` : ''
  console.log(`${verdict.padEnd(12)} ${n.padEnd(12)} unmodified: ${show(r.base)} | H1 only: ${show(r.h1)}`)
}
console.log(`${ok}/${Object.keys(checks).length} scenarios as expected`)
process.exitCode = ok === Object.keys(checks).length ? 0 : 1
