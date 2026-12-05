// dsh-prime-memory 0.26.72 与它宿主半侧的 EDSL 改写的场景 (只差条目 id: 原插件 dsh-memory, 改写 edsl-memory).
// 用法: node make-memory.mjs, 写出 scenarios/memory-compare.json 与 scenarios/edsl-memory-compare.json. 跑法见 run-memory.sh.
// 原插件写设置时写死条目 id dsh-memory; 经 /dsh-memory/rpc/settings-set 写一次开关, 看写进了哪个条目.
//
// 引擎每起一次, 原插件的 dist/util/filelog.js 给 process 加一个 beforeExit 监听器 (FINDINGS P3), 所以 proc 的 beforeExit
// 数就是"引擎起了几次". 原插件 inject 了 webServer、tools、llm 等, 它们任何一个重启都重跑 apply; 改写的引擎只在根上起一次.
import fs from 'node:fs'

const CORE = ['memory_search', 'conversation_search', 'memory_read_scene', 'memory_receipts', 'memory_slot_list', 'memory_slot_write', 'memory_slot_close']
const OPT_IN = ['memory_add', 'memory_delete', 'memory_graph_admin', 'memory_import', 'memory_migrate_relation', 'memory_reproject',
  'memory_ruminate_cancel', 'memory_ruminate_status', 'memory_skill_archive', 'memory_skill_list', 'memory_skill_pin', 'memory_skill_read', 'memory_update']
const DEFAULT_ON = ['memory_write', 'memory_search_graph', 'memory_room_admin', 'memory_ruminate', 'memory_conflicts']
const EVENTS = ['agent/pre-step', 'agent/created', 'session/event', 'llm/adapters-updated', 'internal/service', 'loader/volatile-update']

function scenario(id) {
  const s = []
  const look = (label, full = true) => {
    s.push({ op: 'epoch', id, label }, { op: 'proc', label })
    s.push({ op: 'tools', names: CORE, label: `${label} (核心)` }, { op: 'tools', names: DEFAULT_ON, label: `${label} (默认开)` }, { op: 'tools', names: OPT_IN, label: `${label} (默认关)` })
    if (!full) return
    s.push({ op: 'routes', prefix: '/dsh-memory/', label }, { op: 'commands', names: ['memory'], label }, { op: 'projections', keys: ['memorySlots', 'memoryRecall'], label })
    for (const event of EVENTS) s.push({ op: 'listeners', event, label })
  }
  const restart = (entry, label) => {
    s.push({ op: 'disable', id: entry }, { op: 'settle' }, { op: 'enable', id: entry }, { op: 'settle' }, { op: 'wait', ms: 3000 })
    look(label)
  }

  s.push({ op: 'settle' }, { op: 'wait', ms: 3000 })
  s.push({ op: 'entries', match: 'memory', label: '装上后' }, { op: 'fibers', id, label: '装上后' })
  look('装上后')

  restart('webserver', 'webServer 重启 1 次')
  restart('webserver', 'webServer 重启 2 次')
  restart('tools', 'tools 重启 1 次')
  restart('tools', 'tools 重启 2 次')
  restart('llm', 'llm 重启后')
  restart('commands', 'commands 重启后')
  restart('session-projection', 'sessionProjections 重启后')

  // 缺席: webServer 与 llm 停着时原插件起不来 (它们是 inject); 改写的根不等它们, 工具照样在
  s.push({ op: 'disable', id: 'llm' }, { op: 'disable', id: 'webserver' }, { op: 'settle' }, { op: 'wait', ms: 3000 })
  s.push({ op: 'fibers', id, label: 'llm 与 webServer 停着' })
  look('llm 与 webServer 停着', false)
  s.push({ op: 'enable', id: 'llm' }, { op: 'enable', id: 'webserver' }, { op: 'settle' }, { op: 'wait', ms: 3000 })
  look('llm 与 webServer 回来后')

  // 热更新 live 节: 打开默认关的三组、关掉 mutate 组; fiber 不重挂, 引擎不重起
  s.push({ op: 'config', id, merge: { live: { toolLegacy: true, toolGraphAdmin: true, skillsEnabled: true, toolMutate: false } } }, { op: 'settle' }, { op: 'wait', ms: 3000 })
  s.push({ op: 'fibers', id, label: '热更新后' })
  look('热更新后', false)
  s.push({ op: 'config', id, merge: { live: { toolLegacy: false, toolGraphAdmin: false, skillsEnabled: false, toolMutate: true } } }, { op: 'settle' }, { op: 'wait', ms: 3000 })
  look('热更新回去后', false)

  // 经管理接口写开关 (面板的路径): 原插件 settings.update('dsh-memory', { live }) 写条目配置, loader 热更新
  const setLive = (patch, label) => {
    s.push({ op: 'webPost', path: '/dsh-memory/rpc/settings-set', body: patch, label }, { op: 'settle' }, { op: 'wait', ms: 3000 })
    s.push({ op: 'entryConfig', id, keys: ['live'], label })
    if (id !== 'dsh-memory') s.push({ op: 'entryConfig', id: 'dsh-memory', keys: ['live'], label: `${label} (停用的原条目)` })
    look(label, false)
  }
  s.push({ op: 'browserAuth', label: '面板' })
  setLive({ toolLegacy: true }, '面板打开 legacy 后')
  setLive({ toolLegacy: false }, '面板关掉 legacy 后')

  s.push({ op: 'disable', id }, { op: 'settle' }, { op: 'wait', ms: 1500 })
  s.push({ op: 'fibers', id, label: '停用后' })
  look('停用后')
  s.push({ op: 'done' })
  return s
}

fs.writeFileSync(new URL('./scenarios/memory-compare.json', import.meta.url), JSON.stringify(scenario('dsh-memory'), null, 1) + '\n')
fs.writeFileSync(new URL('./scenarios/edsl-memory-compare.json', import.meta.url), JSON.stringify(scenario('edsl-memory'), null, 1) + '\n')
