// dsh-image-gen 0.11.4 与它宿主半侧的 EDSL 改写的场景 (只差条目 id). 用法: node make-imagegen.mjs, 写出
// scenarios/image-gen.json 与 scenarios/edsl-image-gen.json. 跑法见 run-imagegen.sh.
import fs from 'node:fs'

const B = '/plugins/dsh-image-gen/'
const TOOLS = ['canvas_state', 'view_canvas', 'generate_image', 'generate_images', 'edit_image', 'find_inspiration']
const CRED = ['credentials/reference-updated', 'credentials/record-updated']
const HEALTH = B + 'settings-health'
const LOGIN = B + 'subscription-login'

function scenario(id) {
  const s = []
  const look = (label) => {
    s.push({ op: 'tools', names: TOOLS, label }, { op: 'routes', prefix: B, label }, { op: 'route', path: HEALTH, label },
      { op: 'sectionText', prefix: 'dsh-image-gen', layer: 'contexts', label })
    for (const event of CRED) s.push({ op: 'listeners', event, label })
  }
  const restart = (entry) => s.push({ op: 'disable', id: entry }, { op: 'wait', ms: 800 }, { op: 'enable', id: entry }, { op: 'settle' }, { op: 'wait', ms: 1500 })

  s.push({ op: 'settle' }, { op: 'wait', ms: 3000 })
  s.push({ op: 'entries', match: 'image-gen', label: '装上后' }, { op: 'fibers', id, label: '装上后' }, { op: 'epoch', id, label: '装上后' })
  look('装上后')
  s.push({ op: 'browserAuth', label: '装上后' }, { op: 'webPost', path: HEALTH, body: {}, label: '装上后 (POST 答 405)' })

  // systemPrompt 换实例三次: credentials 上的监听器是否累积 (审计 R1). 这一版宿主的 credentials 依赖 systemPrompt,
  // 所以条目整个跟着重来 (epoch 与路由处理器看得出)
  for (let i = 1; i <= 3; i++) restart('system-prompt')
  look('systemPrompt 重启三次后')
  s.push({ op: 'epoch', id, label: 'systemPrompt 重启三次后' })
  s.push({ op: 'fibers', id, label: 'systemPrompt 重启三次后' })

  // tools 换实例: 谁重来
  restart('tools')
  look('tools 重启后')
  s.push({ op: 'epoch', id, label: 'tools 重启后' })

  // 配置热更新 (volatile): 提示上下文换成新的提供方, 不重挂
  s.push({ op: 'config', id, merge: { provider: 'openai' } }, { op: 'wait', ms: 1000 })
  look('config 改 provider 后')
  s.push({ op: 'epoch', id, label: 'config 改 provider 后' }, { op: 'config', id, merge: { provider: 'google' } }, { op: 'wait', ms: 800 })

  // 订阅登录起 OAuth 回调服务器, 停用条目后它还在不在 (审计 R2)
  s.push({ op: 'proc', label: '登录前' })
  s.push({ op: 'webPost', path: LOGIN, body: { provider: 'chatgpt-sub' }, label: '订阅登录' }, { op: 'wait', ms: 500 })
  s.push({ op: 'proc', label: '登录后' })
  s.push({ op: 'disable', id }, { op: 'wait', ms: 1500 })
  s.push({ op: 'proc', label: '停用后' })
  look('停用后')
  s.push({ op: 'enable', id }, { op: 'settle' }, { op: 'wait', ms: 2000 })

  // 工具名被占时装上
  s.push({ op: 'disable', id }, { op: 'wait', ms: 800 }, { op: 'squatTool', name: 'edit_image' }, { op: 'enable', id }, { op: 'settle' }, { op: 'wait', ms: 2000 })
  s.push({ op: 'fibers', id, label: '工具名被占', errorChars: 200 })
  look('工具名被占')
  s.push({ op: 'unsquatTool', name: 'edit_image' })
  restart('tools')
  s.push({ op: 'fibers', id, label: '占位撤掉、tools 重启后' })
  look('占位撤掉、tools 重启后')

  s.push({ op: 'disable', id }, { op: 'wait', ms: 1000 })
  look('最后停用')
  s.push({ op: 'done' })
  return s
}

const here = new URL('./scenarios/', import.meta.url)
fs.writeFileSync(new URL('image-gen.json', here), JSON.stringify(scenario('image-gen'), null, 1) + '\n')
fs.writeFileSync(new URL('edsl-image-gen.json', here), JSON.stringify(scenario('edsl-image-gen'), null, 1) + '\n')
