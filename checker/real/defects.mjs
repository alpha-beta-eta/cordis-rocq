// defects.sh 的判定: 从各场景的 out.json 检查论文附录 A 的 22 个缺陷 (编号同 ../ablation-defects.json).
// 每条先检查对照 (装上后正常), 再检查缺陷的表现; 对照不成立或缺输出是"无结论", 不算复现.
// 退出码: 22 条全部复现为 0, 否则为 1.
import fs from 'node:fs'

const defects = JSON.parse(fs.readFileSync(new URL('../ablation-defects.json', import.meta.url), 'utf8')).defects
const prefix = process.env.DEFECTS_PREFIX ?? 'defect'   // 换了插件版本或宿主时由 defects.sh 设
const cache = {}
const out = n => cache[n] ??= JSON.parse(fs.readFileSync(`/tmp/cordis-real-${prefix}-${n}/out.json`, 'utf8'))
class Inconclusive extends Error {}
const need = (ok, why) => { if (!ok) throw new Inconclusive(why) }
// 场景 n 里标签为 label 的那条 op 记录
const at = (n, op, label, more = () => true) => {
  const e = out(n).find(e => e.op === op && e.label === label && more(e))
  need(e, `${n}: no ${op} "${label}"`)
  return e
}
const active = e => e.fibers.filter(f => f.trim().endsWith(' ACTIVE')).length

// A 类路由泄漏: 正常停用会撤销; 撞名失败再停用以后, 先登记的那条还在, 而且之后再也装不回去
const routeLeak = n => () => {
  need(at(n, 'route', '装上后').registered && !at(n, 'route', '停用后').registered, 'control: a plain disable should remove the route')
  return at(n, 'route', '再停用后').registered && at(n, 'fibers', '撤掉占位再启用').fibers.some(f => f.includes('FAILED: webserver: duplicate'))
}
const proc = label => at('process', 'proc', label)
const added = label => { const base = new Set(at('base', 'proc', '空宿主').globals); return proc(label).globals.filter(g => !base.has(g)) }
const slotsLeft = (label, ...names) => () => names.every(s => added(label).some(g => g.includes(s)))
const count = (e, ev) => { const v = e.listeners[ev]; return typeof v === 'number' ? v : (v?.length ?? 0) }

const checks = {
  'A-whale-widget': routeLeak('whale'),
  'A-dshmarket': routeLeak('dshmarket'),
  'A-dsh-remote': routeLeak('dsh-remote'),
  'A-workbuddy': routeLeak('workbuddy'),
  'A-qqbot': routeLeak('qqbot'),
  // 后果与 checker 不同 (D): 不泄漏, 而是设置接口由占位者应答, 插件的 fiber 状态与没有撞名时一样
  // (14 个 ACTIVE, 1 个在等可选服务, 停在 PENDING), 没有失败的
  'A-free-search': () => {
    need(!out('free-search').some(e => e.op === 'squat' && e.error), 'control: the squat should succeed after the disable')   // 停用还没生效时占位会撞上插件自己的路由
    const states = e => e.fibers.map(f => f.trim().split(' ')[1]).sort().join()
    return states(at('free-search', 'fibers', '占位时启用')) === states(at('restarts', 'fibers', '装上后', e => e.id === 'web-search-free')) &&
      !states(at('free-search', 'fibers', '占位时启用')).includes('FAILED') && at('free-search', 'get', '占位时启用').status === 418
  },
  'A-dsh-ops': () => {
    const plain = at('ops', 'sections', '正常再启用后 (对照)').names, n = names => Math.max(...names.filter(s => s.includes(':mode-ptc')).map(s => Number(s.split(':')[3] ?? 1)))
    need(n(plain) <= 2, 'control: numbers should not grow on a plain restart')
    return n(at('ops', 'sections', '撤掉占位后再启用').names) > 2 && n(at('ops', 'sections', '再正常重启一次').names) > n(at('ops', 'sections', '撤掉占位后再启用').names)
  },
  "A'-windows-mcp": () => {
    need(at('windows-mcp', 'get', '对照: 不存在的路由').status === 404, 'control: an unknown path should be 404')
    const h = l => at('windows-mcp', 'route', l).handler
    return at('windows-mcp', 'get', '停用后').status === 200 && h('装上后') === h('停用后') && h('停用后') === h('再启用后')
  },
  "A'-mobile-plugin": () => out('mobile').filter(e => e.op === 'routes' && e.label === '停用后').reduce((s, e) => s + e.http, 0) === 286,
  'B-mobile-plugin': slotsLeft('dsh-mobile 停用后', 'dsh-mobile-plugin.archived-prune', 'dsh-mobile-plugin.inbox-cleared-once', '__dshZeroNewsCurrent'),
  'B-whale-widget': () => { need(at('base', 'proc', '空宿主').dns === 'verbatim', 'control: dns order of an empty host'); return proc('dsh-whale-widget 停用后').dns === 'ipv4first' },
  'B-prime-memory': () => { need(count(at('base', 'proc', '空宿主'), 'beforeExit') === 0, 'control: beforeExit of an empty host'); return count(proc('dsh-memory 停用后'), 'beforeExit') === 1 && count(proc('dsh-memory 再启用后'), 'beforeExit') === 2 },
  'B-superagent': slotsLeft('session-superagent 停用后', 'dsh-session-superagent.activeRoutes', 'dsh-session-superagent.inFlight', 'dsh-session-superagent.timers'),
  'B-cost-meter': slotsLeft('cost-meter 停用后', 'dsh-cost-meter.billion-context.peers.v1'),
  'B-ds-harness-remote': slotsLeft('ds-harness-remote 停用后', 'ds-harness-remote.hmr-safe-settings-pump'),
  'B-dsh-im': () => count(at('im', 'proc', 'xmanrui-dsh-im 停用后'), 'exit') > count(at('base', 'proc', '空宿主'), 'exit'),
  'C-free-search': () => { const f = l => active(at('restarts', 'fibers', l, e => e.id === 'web-search-free')); need(f('装上后') > 1, 'control: the plugin should start its child fibers'); return f('systemPrompt 重启 1 次') === 1 },
  'C-dshmarket': () => { const f = l => active(at('restarts', 'fibers', l, e => e.id === 'dsh-market')); return f('webServer 重启后') === f('装上后') + 1 },
  'C-dsh-remote': () => {
    const has = l => at('late-skills', 'skillProviders', l).names.includes('dsh-remote')
    need(has('装上后') && has('插件重启后'), 'control: the provider should be there after a plain start')
    return !has('skills 重启后') && !has('skills 晚到')
  },
  'C-ds-harness-remote': () => { need(at('harness-web', 'routes', '装上后').http === 1, 'control: one route after a plain start'); return at('harness-web', 'routes', 'webServer 重启后').http === 0 && at('harness-web', 'fibers', 'webServer 晚到').fibers.some(f => f.includes('FAILED')) },
  'C-token-diet': () => { need(at('token-diet', 'route', '装上后').registered, 'control: route after a plain start'); return !at('token-diet', 'route', 'webServer 重启后').registered && active(at('token-diet', 'fibers', 'webServer 重启后')) === 2 },
  // 后果与 checker 不同 (D): 两种安装次序都是 dsh-remote 得到服务, 另一方照常 ACTIVE
  'C-dshRemote-pair': () => ['pair-ab', 'pair-ba'].every(n => at(n, 'services', '落定后').owners.join() === 'dsh-remote' && active(at(n, 'fibers', '落定后', e => e.id === 'ds-harness-remote')) > 0),
}

const ids = Object.keys(defects).filter(id => defects[id].real !== 'X')
let ok = 0
const results = {}
for (const id of ids) {
  let r
  try { r = checks[id]() ? 'reproduced' : 'NOT reproduced' } catch (e) { r = `INCONCLUSIVE (${e instanceof Inconclusive ? e.message : e.code ?? e.message})` }
  if (r === 'reproduced') ok++
  results[id] = r
  console.log(`${r.padEnd(15)} ${id.padEnd(22)} ${defects[id].what}`)
}
console.log(`${ok}/${ids.length} defects reproduced on the real host`)
// DEFECTS_JSON=<文件>: 把判定也写成 JSON, 附上两个插件停用后留下的全局属性 (新版改了属性名, 上面的判定按旧名会说没有复现)
if (process.env.DEFECTS_JSON) {
  const left = (label, own) => { try { return added(label).filter(g => own.test(g)) } catch { return null } }
  fs.writeFileSync(process.env.DEFECTS_JSON, JSON.stringify({ results, slots: { 'dsh-mobile-plugin': left('dsh-mobile 停用后', /mobile|zeronews/i), 'dsh-cost-meter': left('cost-meter 停用后', /cost-meter|model-connect/i) } }, null, 2) + '\n')
}
process.exitCode = ok === ids.length ? 0 : 1
