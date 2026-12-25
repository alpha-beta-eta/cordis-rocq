// dsh-ops 的模式开关 (edsl/PROTOTYPE.md 10.53): 量两件事, 给"按开关拆开的键"定形.
//   1. 运行期改开关 (都是 volatile 叶子): loader 只热更新、不重挂时, 原插件实际怎么变;
//   2. 带着关掉的开关重挂条目 (停用再启用) 后剩下的结构: 每个 fiber 上的监听器、段、每个 agent 的工具.
// 用法: node make-ops-switch.mjs <条目 id> [引擎路径]
const [id, engine] = process.argv.slice(2)
const s = []
const agents = ['a1', 'a2', 'a3', 'a4', 'a5']
const look = (label, detail = false) => {
  s.push({ op: 'fibers', id, label, errorChars: 600 }, { op: 'epoch', id, label },
         { op: 'hooksOf', id, label, detail }, { op: 'sections', prefix: 'dsh-ops:', label },
         { op: 'entryConfig', id, keys: ['global', 'standard', 'ptc'], label })
  for (const a of agents) s.push({ op: 'toolNames', agent: a, pattern: '.', label })
}
const diag = (label) => engine && s.push({ op: 'diag', module: engine, fns: ['undeclared', 'stray', 'unclaimed'], label })
const settle = (ms) => s.push({ op: 'settle' }, { op: 'wait', ms })
const agent = (a, preset) => s.push({ op: 'agentCreate', id: a }, { op: 'agentPreset', id: a, preset, label: preset })
const remount = (label) => { s.push({ op: 'disable', id }); settle(1000); s.push({ op: 'enable', id }); settle(5000); look(label, true); diag(label) }
// 改写: 每步都带 detail (fiber 的 uid) 与诊断, 看哪些部件重载了
const change = (merge, label) => { s.push({ op: 'config', id, merge }); settle(2000); look(label, Boolean(engine)); diag(label) }

settle(5000)
agent('a1', 'standard'); agent('a2', 'ops-ptc'); agent('a3', 'cordis'); agent('a4', 'minimal'); agent('a5', 'ptc')
s.push({ op: 'wait', ms: 3000 })
look('默认', true)
diag('默认')
// 1. 运行期改开关, 不重挂
change({ standard: { enabled: false } }, '运行期关 standard')
change({ standard: { enabled: true } }, '运行期开 standard')
change({ ptc: { dynamicTools: false } }, '运行期关 ptc.dynamicTools')
change({ ptc: { dynamicTools: true } }, '运行期开 ptc.dynamicTools')
change({ global: { hideOfficialTools: false } }, '运行期关 global.hideOfficialTools')
change({ global: { hideOfficialTools: true } }, '运行期开 global.hideOfficialTools')
// 2. 带着关掉的开关重挂
change({ standard: { enabled: false } }, '再关 standard')
remount('standard 关, 重挂')
change({ standard: { enabled: true } }, '重挂后运行期开 standard')
remount('standard 开回, 重挂')
change({ ptc: { dynamicTools: false } }, '再关 ptc.dynamicTools')
remount('ptc.dynamicTools 关, 重挂')
change({ ptc: { dynamicTools: true }, global: { hideOfficialTools: false } }, '开回 ptc.dynamicTools, 关 global.hideOfficialTools')
remount('global.hideOfficialTools 关, 重挂')
s.push({ op: 'disable', id }); settle(1000)
s.push({ op: 'proc', label: '最后停用' })
s.push({ op: 'done' })
console.log(JSON.stringify(s, null, 1))
