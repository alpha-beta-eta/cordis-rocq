// zhu1090093659/dsh-web 的 issue 草稿 (docs/plugin-issues/zhu1090093659__dsh-web.md) 在最新发布版 (@linxin666/* 0.4.23) 上复现.
// 用法: node make-recheck-web.mjs, 写出 scenarios/rl-web-*.json; 跑法见 run-recheck-web.sh. 全部在 dsh-host-alpha (0.2.3-alpha.4) 上跑.
//   rl-web-team     Issue 1: task-board-team 的 globalThis 闸门撤销时不复位. 与 make-newround.mjs 的 nr-team 同一个场景, 换成 0.4.23:
//                   停用再启用 team 后它的工具 team_comment 与 user-questions/request 上的监听器是否回来; 再把看板停用启用一次
//   rl-web-ledger   Issue 2: task-board 在构造 TaskBoardHostService (取账本锁, 起锁心跳) 之后、登记释放它的 effect 之前抛错.
//                   先停用启用一次作对照 (正常时锁随停用释放); 再由驱动占住看板的第 4 个工具名 task_board_update
//                   (buildTaskBoardTools 的次序是 list get create update ...), 让 registry.register 抛错; 看 fiber 的错误、
//                   账本锁文件的 fd 与 mtime (心跳 30 秒一次)、前 3 个工具是否残留; 停用后再看; 撤掉占位再启用, 看是否报
//                   "ledger is already owned by process"
//   rl-web-agents   Issue 4: dsh-agents 自己的条目 dsh-agents 与 dsh-web-all 的条目 web-ui-agents 同装. 装上后两行各是什么状态,
//                   /dsh-agents/api 路由与 squads_* 工具; 依次停用、再启用每一行, 看失败的那一行是否接手
//   rl-web-archive / rl-web-archive-ctl   Issue 6: session-archive 的 stop() 不中止正在跑的自动周期. 驱动建两个真实会话 (agentCreate),
//                   经 workspaceRegistry.archiveSession 归档, 停用插件, 把账本里它们的归档时间改成 3 天前、nextCheckAt 改成过去
//                   (插件 start() 时据此 2 秒后补跑一次周期), 在 sessions/zz-filler 下建 3000 个空目录让清点变慢, 打开自动删除
//                   (autoDeleteDays 1), 启用; 等到 state.json 的 nextCheckAt 之后 100 ms (周期已开始) 立即停用 (rl-web-archive),
//                   或不停用 (rl-web-archive-ctl, 对照: 证明这套准备确实会删). 之后看两个会话的目录还在不在、state.json 的 lastDeleteRun
//   rl-web-archive-late  同上, 但停用卡在删除阶段内: 周期 (executeDelete 第 1 步 unarchiveSessions) 把任一会话移出归档集时
//                   立即停用 (第 1 步逐个 await, 第 2、3 步之间驱动插不进去), 看之后是否仍删掉会话目录
import fs from 'node:fs'

const out = (name, steps) => fs.writeFileSync(new URL(`./scenarios/${name}.json`, import.meta.url), JSON.stringify(steps, null, 1) + '\n')
const start = [{ op: 'settle' }, { op: 'wait', ms: 4000 }]
const bounce = (id) => [{ op: 'disable', id }, { op: 'settle' }, { op: 'enable', id }, { op: 'settle' }, { op: 'wait', ms: 3000 }]

{
  const look = (label) => [
    { op: 'fibers', id: 'ui-task-board-team', label },
    { op: 'tools', names: ['team_comment'], label },
    { op: 'listeners', event: 'user-questions/request', label },
    { op: 'routes', prefix: '/api/task-board-team', label },
  ]
  out('rl-web-team', [
    ...start, { op: 'entries', match: 'task-board', label: '装上后' }, { op: 'fibers', id: 'ui-task-board', label: '装上后' },
    ...look('装上后'),
    ...bounce('ui-task-board-team'), ...look('team 停用再启用后'),
    ...bounce('ui-task-board'), ...look('看板停用再启用后'),
    { op: 'proc', label: '结束时' },
    { op: 'done' },
  ])
}

{
  const ID = 'ui-task-board'
  const TOOLS = ['task_board_list', 'task_board_get', 'task_board_create', 'task_board_update', 'task_board_set_parent', 'task_board_run', 'task_board_manage', 'task_board_schedule']
  const LOCK = '$DSH_HOME/task-board/ledger-v2.lock'
  const look = (label, errorChars = 160) => [
    { op: 'fibers', id: ID, label, errorChars },
    { op: 'tools', names: TOOLS, label },
    { op: 'fds', match: 'task-board', label },
    { op: 'stat', path: LOCK, label },
    { op: 'proc', label },
  ]
  out('rl-web-ledger', [
    ...start, { op: 'entries', match: 'task-board', label: '装上后' }, ...look('装上后'),
    { op: 'disable', id: ID }, { op: 'settle' }, { op: 'wait', ms: 1500 }, ...look('对照: 正常停用后'),
    { op: 'enable', id: ID }, { op: 'settle' }, { op: 'wait', ms: 3000 }, ...look('对照: 再启用后'),
    { op: 'disable', id: ID }, { op: 'settle' }, { op: 'wait', ms: 1500 },
    { op: 'squatTool', name: 'task_board_update' }, { op: 'tools', names: ['task_board_update'], label: '占位后' },
    { op: 'enable', id: ID }, { op: 'settle' }, { op: 'wait', ms: 3000 }, ...look('工具名被占时启用', 1200),
    { op: 'disable', id: ID }, { op: 'settle' }, { op: 'wait', ms: 1500 }, ...look('失败后停用'),
    { op: 'wait', ms: 35000 }, { op: 'stat', path: LOCK, label: '停用 35 秒后 (心跳 30 秒)' },
    { op: 'unsquatTool', name: 'task_board_update' },
    { op: 'enable', id: ID }, { op: 'settle' }, { op: 'wait', ms: 3000 }, ...look('撤掉占位再启用', 1200),
    { op: 'done' },
  ])
}

{
  const TOOLS = ['squads_list', 'squads_read', 'squads_create', 'squads_update', 'squads_delete', 'squads_run_member', 'squads_run_squad']
  const look = (label) => [
    { op: 'entries', match: 'agents', label },
    { op: 'fibers', id: 'dsh-agents', label, errorChars: 600 },
    { op: 'fibers', id: 'web-ui-agents', label, errorChars: 600 },
    { op: 'routes', prefix: '/dsh-agents/api', label },
    { op: 'tools', names: TOOLS, label },
  ]
  const off = (id) => [{ op: 'disable', id }, { op: 'settle' }, { op: 'wait', ms: 3000 }]
  const on = (id) => [{ op: 'enable', id }, { op: 'settle' }, { op: 'wait', ms: 3000 }]
  out('rl-web-agents', [
    { op: 'settle' }, { op: 'wait', ms: 8000 }, ...look('装上后'),
    ...off('dsh-agents'), ...look('停用 dsh-agents 后'),
    ...on('dsh-agents'), ...look('再启用 dsh-agents 后'),
    ...off('web-ui-agents'), ...look('停用 web-ui-agents 后'),
    ...on('web-ui-agents'), ...look('再启用 web-ui-agents 后'),
    { op: 'done' },
  ])
}

{
  const ID = 'session-archive'
  const S = '$DSH_HOME/dsh-session-archive/state.json'
  const archive = (stop, late = false) => [
    ...start, { op: 'entries', match: 'archive', label: '装上后' },
    { op: 'agentCreate', id: 'a1' }, { op: 'agentCreate', id: 'a2' }, { op: 'wait', ms: 2000 },
    { op: 'sessionArchive', id: 'a1', label: '归档' }, { op: 'sessionArchive', id: 'a2', label: '归档' },
    { op: 'agentDispose', id: 'a1' }, { op: 'agentDispose', id: 'a2' }, { op: 'wait', ms: 1000 },
    { op: 'sessionFiles', ids: ['a1', 'a2'], label: '归档后' },
    { op: 'disable', id: ID }, { op: 'settle' },
    { op: 'archiveSeed', ids: ['a1', 'a2'], ageDays: 3, label: '账本: 3 天前归档' },
    { op: 'fillDirs', path: '$DSH_HOME/sessions/zz-filler', count: 3000, label: '填充' },
    { op: 'config', id: ID, merge: { autoDeleteEnabled: true, autoDeleteDays: 1 } },
    { op: 'enable', id: ID },
    late ? { op: 'waitUnarchived', ids: ['a1', 'a2'], any: true, label: '周期取消归档第一个后' } : { op: 'waitJsonTime', path: S, key: 'nextCheckAt', offsetMs: 100, label: '周期开始后 100 ms' },
    ...(late ? [{ op: 'sessionFiles', ids: ['a1', 'a2'], label: '停用前一刻' }] : []),
    ...(stop ? [{ op: 'disable', id: ID }, { op: 'now', label: '停用完成' }, { op: 'sessionFiles', ids: ['a1', 'a2'], label: '停用完成时' }, { op: 'fibers', id: ID, label: '停用后' }] : []),
    { op: 'wait', ms: 15000 },
    { op: 'sessionFiles', ids: ['a1', 'a2'], label: '15 秒后' },
    { op: 'readJson', path: S, keys: ['lastDeleteRun', 'nextCheckAt'], label: '15 秒后' },
    { op: 'entries', match: 'archive', label: '结束时' },
    { op: 'done' },
  ]
  out('rl-web-archive', archive(true))
  out('rl-web-archive-ctl', archive(false))
  out('rl-web-archive-late', archive(true, true))
}
