// @tencent-connect/dsh-qqbot 0.5.5 与它宿主半侧的 EDSL 改写的场景 (只差条目 id). 用法: node make-qqbot.mjs, 写出
// scenarios/qq-questions.json 与 scenarios/edsl-qq-questions.json. 跑法见 run-qqbot.sh (宿主连 qqgate/ 起的假 QQ 网关).
import fs from 'node:fs'

const EVENTS = ['system-prompt/assemble', 'session/event', 'agent/assistant-stream', 'approval/request', 'user-questions/request']

function scenario(id) {
  const s = []
  const look = (label) => {
    s.push({ op: 'qqState', label }, { op: 'tools', names: ['qqbot_send_file'], label }, { op: 'routes', prefix: '/qqbot/', label })
    for (const event of EVENTS) s.push({ op: 'listeners', event, label })
  }
  const restart = (entry) => s.push({ op: 'disable', id: entry }, { op: 'wait', ms: 800 }, { op: 'enable', id: entry }, { op: 'settle' }, { op: 'wait', ms: 1500 })

  s.push({ op: 'settle' }, { op: 'wait', ms: 3000 })
  s.push({ op: 'entries', match: 'qqbot', label: '装上后' }, { op: 'entries', match: 'question', label: '装上后' }, { op: 'fibers', id, label: '装上后' }, { op: 'epoch', id, label: '装上后' })
  // bot 可能先于假网关启动, SDK 退避重连; 等它连上
  s.push({ op: 'qqWait', identifies: 1, ms: 90000, label: '装上后' })
  look('装上后')

  // QQ 会话的提问: 宿主为这个私聊建 agent, 以它提问, 题目经 QQ 发出、经 QQ 回答
  s.push({ op: 'qqChat', user: 'U1', text: '你好', label: '装上后' }, { op: 'qqAsk', user: 'U1', tag: 'first', label: '装上后' })

  // 重载两次 (条目停掉再启用). 宿主启动时 user-questions 可能还没激活, 原插件 apply 那一刻取不到它就不装问答通道
  // (审计 C2); 第一次重载时它在, 原插件把 userQuestions.ask 换掉; 第二次重载时标记还在, 新实例跳过安装, 旧闭包查的是
  // 已经 dispose 的会话管理器 (审计 S3)
  restart(id)
  s.push({ op: 'qqWait', identifies: 2, ms: 90000, label: '重载后' })
  look('重载后')
  s.push({ op: 'qqChat', user: 'U2', text: '又来了', label: '重载后' }, { op: 'qqAsk', user: 'U2', tag: 'reload', label: '重载后' })
  restart(id)
  s.push({ op: 'qqWait', identifies: 3, ms: 90000, label: '再重载后' }, { op: 'qqState', label: '再重载后' })
  s.push({ op: 'qqChat', user: 'U3', text: '第三次', label: '再重载后' }, { op: 'qqAsk', user: 'U3', tag: 'again', label: '再重载后' })

  // tools 换实例: 原插件不 inject tools, 新实例上没有它的工具 (审计 S1/C2); 改写只重载 send-file 子 fiber
  restart('tools')
  s.push({ op: 'epoch', id, label: 'tools 重启后' })
  look('tools 重启后')

  // 停用: bot 断开, 登记撤掉; 原插件留下 userQuestions.ask 的补丁
  s.push({ op: 'disable', id }, { op: 'wait', ms: 1500 })
  look('停用后')
  s.push({ op: 'fibers', id, label: '停用后' }, { op: 'done' })
  return s
}

fs.writeFileSync(new URL('./scenarios/qq-questions.json', import.meta.url), JSON.stringify(scenario('im-qqbot'), null, 1) + '\n')
fs.writeFileSync(new URL('./scenarios/edsl-qq-questions.json', import.meta.url), JSON.stringify(scenario('edsl-qqbot'), null, 1) + '\n')
