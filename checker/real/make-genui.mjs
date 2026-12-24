// dsh-genui 0.3.4 与它宿主半侧的 EDSL 改写的场景 (只差条目 id). 用法: node make-genui.mjs, 写出
// scenarios/genui.json 与 scenarios/edsl-genui.json. 跑法见 run-genui.sh.
import fs from 'node:fs'

const API = '/api/dsh-genui/prompt'
const PATHS = [API, '/dsh-genui/runtime.js', '/dsh-genui/runtime.js.map']
const KEYS = ['promptMode', 'promptEnabled', 'showPromptToggle', 'edslData']
// loader 写回磁盘的 profile 补丁层 (cordis.patch.yml; cordis.yml 是空的根): 原插件经 settings 写的档位落在这里,
// 改写的档位 (edslData) 也应当随条目落盘 (edsl/EDSL.md 20.6). 记下这个条目在文件里的那几行
const disk = (id) => ({ op: 'fileGrep', path: '$DSH_HOME/profiles/web/cordis.patch.yml', match: `id: ${id}`, context: 9 })

function scenario(id) {
  const s = []
  const look = (label, more = []) => {
    s.push({ op: 'sectionText', prefix: 'genui', label })
    for (const x of more) s.push({ ...x, label })
  }
  const routes = (label) => { for (const path of PATHS) s.push({ op: 'route', path, label }) }
  const post = (body, label) => { s.push({ op: 'webPost', path: API, body, label }, { op: 'wait', ms: 800 }) }
  const restart = (entry, label) => { s.push({ op: 'disable', id: entry }, { op: 'wait', ms: 800 }, { op: 'enable', id: entry }, { op: 'settle' }, { op: 'wait', ms: 1500 }); routes(label) }

  s.push({ op: 'settle' }, { op: 'wait', ms: 2000 })
  s.push({ op: 'entries', match: 'genui', label: '装上后' }, { op: 'fibers', id, label: '装上后' }, { op: 'epoch', id, label: '装上后' })
  look('装上后', [{ op: 'get', path: API }, { op: 'entryConfig', id, keys: KEYS }])
  routes('装上后')

  // 经档位端点改档位: 写进条目配置, 段换文本; 路由与条目根是否重来
  post({ mode: 'plus' }, 'POST plus')
  look('POST plus 后', [{ op: 'entryConfig', id, keys: KEYS }, disk(id), { op: 'epoch', id }, { op: 'get', path: API }])
  routes('POST plus 后')
  post({ showPromptToggle: false }, 'POST 只改按钮')
  look('只改按钮后', [{ op: 'entryConfig', id, keys: KEYS }, { op: 'get', path: API }])
  post({ mode: 'off' }, 'POST off')
  look('POST off 后')
  post({ mode: 'mini' }, 'POST mini')
  look('POST mini 后', [{ op: 'get', path: API }, { op: 'entryConfig', id, keys: KEYS }, disk(id)])

  // settings 离开: 端点还在不在, POST 怎样; 回来之后的档位 (审计 C3)
  s.push({ op: 'disable', id: 'settings' }, { op: 'wait', ms: 1000 })
  look('settings 停用', [{ op: 'get', path: API }, { op: 'fibers', id }])
  post({ mode: 'plus' }, 'settings 停用时 POST plus')
  look('停用时 POST 后', [{ op: 'get', path: API }])
  s.push({ op: 'enable', id: 'settings' }, { op: 'settle' }, { op: 'wait', ms: 1500 })
  look('settings 回来', [{ op: 'get', path: API }, { op: 'entryConfig', id, keys: KEYS }, { op: 'fibers', id }])

  // systemPrompt 换实例: 谁重来
  restart('system-prompt', 'systemPrompt 重启后')
  look('systemPrompt 重启后', [{ op: 'epoch', id }, { op: 'fibers', id }])

  // 条目配置里已有档位 (现在是 mini 或 plus): 整个条目重装, 看它认不认
  s.push({ op: 'config', id, merge: { promptMode: 'plus', promptEnabled: true } }, { op: 'wait', ms: 800 })
  look('config 写 plus 后', [{ op: 'entryConfig', id, keys: KEYS }])
  restart(id, '条目重装后')
  look('条目重装后', [{ op: 'get', path: API }, { op: 'entryConfig', id, keys: KEYS }, disk(id), { op: 'fibers', id }])
  s.push({ op: 'config', id, merge: { promptMode: 'off', promptEnabled: false } }, { op: 'wait', ms: 800 })
  restart(id, 'off 重装后')
  look('off 重装后', [{ op: 'get', path: API }, { op: 'entryConfig', id, keys: KEYS }])
  s.push({ op: 'config', id, merge: { promptMode: 'standard', promptEnabled: true } }, { op: 'wait', ms: 800 })

  // 段名被占时装上, 占位撤掉、systemPrompt 重启后
  s.push({ op: 'disable', id }, { op: 'wait', ms: 800 }, { op: 'squatSection', name: 'genui:cards' }, { op: 'enable', id }, { op: 'settle' }, { op: 'wait', ms: 1500 })
  s.push({ op: 'fibers', id, label: '段名被占' })
  routes('段名被占')
  s.push({ op: 'unsquatSection', name: 'genui:cards' })
  restart('system-prompt', '占位撤掉后')
  look('占位撤掉后', [{ op: 'fibers', id }])

  // 停用: 不剩段与路由
  s.push({ op: 'disable', id }, { op: 'wait', ms: 1000 })
  look('停用后')
  routes('停用后')
  s.push({ op: 'done' })
  return s
}

const here = new URL('./scenarios/', import.meta.url)
fs.writeFileSync(new URL('genui.json', here), JSON.stringify(scenario('genui'), null, 1) + '\n')
fs.writeFileSync(new URL('edsl-genui.json', here), JSON.stringify(scenario('edsl-genui'), null, 1) + '\n')
