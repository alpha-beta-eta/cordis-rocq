// 第三轮审计 (docs/PLUGIN-AUDIT.md "第三轮") 的几条发现, 在真实宿主上复现. 用法: node make-newround.mjs, 写出 scenarios/nr-*.json.
// 跑法见 run-newround.sh. 每个场景只看审计里写的那一处:
//   nr-residue   modlens 与 dsh-m 丢弃 webServer.register 的返回值: 停用后路由是否还在、旧处理器是否还答, 再启用是否撞名
//   nr-team      task-board-team 的 globalThis 闸门撤销时不复位: 停用再启用后它的工具与监听器是否回来
//   nr-genui-ab / nr-genui-ba   两个 genui 的补丁都插入条目 id genui: 两种安装次序下装上的是哪一个, 另一个怎样
//   nr-vision    vision-router 与 vision-toolkit 的 8 个同名工具: 全局与 agent 作用域里各看得见什么, 停用一方之后怎样
//   nr-hindsight hindsight 在 agent 事件里以 detached + unref 起的进程: 有没有起, 插件停用后还在不在 (宿主退出后由 run-newround.sh 再查)
import fs from 'node:fs'

const out = (name, steps) => fs.writeFileSync(new URL(`./scenarios/${name}.json`, import.meta.url), JSON.stringify(steps, null, 1) + '\n')
const start = [{ op: 'settle' }, { op: 'wait', ms: 4000 }]
const bounce = (id) => [{ op: 'disable', id }, { op: 'settle' }, { op: 'enable', id }, { op: 'settle' }, { op: 'wait', ms: 3000 }]

{
  const look = (label) => [
    { op: 'fibers', id: 'modlens', label }, { op: 'fibers', id: 'dshm', label },
    { op: 'routes', prefix: '/modlens', label }, { op: 'routes', prefix: '/dshm', label },
    { op: 'get', path: '/modlens/config', label: `${label} /modlens/config` }, { op: 'get', path: '/dshm', label: `${label} /dshm` },
  ]
  out('nr-residue', [
    ...start, { op: 'entries', match: 'modlens', label: '装上后' }, { op: 'entries', match: 'dshm', label: '装上后' },
    ...look('装上后'),
    { op: 'get', path: '/no-such-route', label: '对照: 不存在的路由' },
    { op: 'disable', id: 'modlens' }, { op: 'disable', id: 'dshm' }, { op: 'settle' }, { op: 'wait', ms: 1500 },
    ...look('停用后'),
    { op: 'enable', id: 'modlens' }, { op: 'enable', id: 'dshm' }, { op: 'settle' }, { op: 'wait', ms: 3000 },
    ...look('再启用后'),
    { op: 'done' },
  ])
}

{
  const look = (label) => [
    { op: 'fibers', id: 'ui-task-board-team', label },
    { op: 'tools', names: ['team_comment'], label },
    { op: 'listeners', event: 'user-questions/request', label },
    { op: 'routes', prefix: '/api/task-board-team', label },
  ]
  out('nr-team', [
    ...start, { op: 'entries', match: 'task-board', label: '装上后' }, { op: 'fibers', id: 'ui-task-board', label: '装上后' },
    ...look('装上后'),
    ...bounce('ui-task-board-team'), ...look('team 停用再启用后'),
    ...bounce('ui-task-board'), ...look('看板停用再启用后'),
    { op: 'proc', label: '结束时' },
    { op: 'done' },
  ])
}

{
  const genui = [
    ...start, { op: 'entries', match: 'genui', label: '装上后' }, { op: 'fibers', id: 'genui', label: '装上后' },
    { op: 'sections', prefix: 'genui', label: '装上后' }, { op: 'tools', names: ['render_ui'], label: '装上后 (changfenhuang 的工具)' },
    { op: 'routes', prefix: '/plugins/@changfenhuang/dsh-genui', label: '装上后' }, { op: 'routes', prefix: '/genui', label: '装上后' },
    { op: 'done' },
  ]
  out('nr-genui-ab', genui)
  out('nr-genui-ba', genui)
}

{
  const SAME = ['vision_ground', 'vision_detect', 'vision_trace', 'vision_crop', 'vision_pixel_diff', 'vision_long_screenshot_ocr', 'vision_extract_foreground', 'vision_html_screenshot']
  const look = (label) => [
    { op: 'fibers', id: 'vision-router', label, errorChars: 300 }, { op: 'fibers', id: 'vision-toolkit', label, errorChars: 300 },
    { op: 'tools', names: SAME, label: `${label} (全局, 同名 8 个)` },
    { op: 'toolNames', pattern: '^vision', label: `${label} 全局` },
    { op: 'toolNames', agent: 'a1', pattern: '^vision', label: `${label} a1` },
  ]
  out('nr-vision', [
    { op: 'settle' }, { op: 'wait', ms: 8000 }, { op: 'entries', match: 'vision', label: '装上后' },
    { op: 'agentCreate', id: 'a1' }, { op: 'wait', ms: 3000 },
    ...look('装上后'),
    { op: 'disable', id: 'vision-toolkit' }, { op: 'settle' }, { op: 'wait', ms: 2000 }, ...look('toolkit 停用后'),
    { op: 'enable', id: 'vision-toolkit' }, { op: 'settle' }, { op: 'wait', ms: 5000 },
    { op: 'disable', id: 'vision-router' }, { op: 'settle' }, { op: 'wait', ms: 2000 }, ...look('router 停用后'),
    { op: 'done' },
  ])
}

{
  const PROCS = 'deepen\\.js|daemon-start\\.js|hindsight-embed|uvx '
  out('nr-hindsight', [
    ...start, { op: 'fibers', id: 'hindsight', label: '装上后' },
    { op: 'pgrep', match: PROCS, label: '装上后' },
    { op: 'agentCreate', id: 'a1' }, { op: 'wait', ms: 8000 },
    { op: 'listeners', event: 'agent/session-start', label: '建 agent 后' },
    { op: 'pgrep', match: PROCS, label: '建 agent 后' },
    { op: 'agentDispose', id: 'a1' }, { op: 'disable', id: 'hindsight' }, { op: 'settle' }, { op: 'wait', ms: 3000 },
    { op: 'fibers', id: 'hindsight', label: '停用后' },
    { op: 'pgrep', match: PROCS, label: '停用后' },
    { op: 'done' },
  ])
}
