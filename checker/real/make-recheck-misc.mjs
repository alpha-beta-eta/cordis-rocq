// 提交 issue 前在最新发布版上重新复现 (docs/plugin-issues 下的几份草稿). 用法: node make-recheck-misc.mjs, 写出 scenarios/rl-misc-*.json.
// 跑法见 run-recheck-misc.sh. 每个场景只看草稿里写的那一处:
//   (vision)            dsh-vision-router 3.5.0 与 @anionex/dsh-vision-toolkit 0.1.54 的 8 个同名工具: 直接用 make-newround.mjs 的 nr-vision.json, 这里不另生成
//   rl-misc-wallpaper   dsh-plugin-wallpaper-engine 1.5.2: 根路径 /diag 已被别的插件 (驱动的 squat) 占住时启用, 插件是否仍 ACTIVE、
//                       渲染页式的上报 GET /diag?msg=… 由谁接收 (占位者答 418, 还是插件答 204 并记进 /wallpaper-engine/diag-log);
//                       /wallpaper-engine/diag 作对照; 占位撤走后 /diag 是否补登记; 插件重启后是否回来
//   rl-misc-market      dshmarket 1.86.1: 先经它自己的 /dsh-market/update-notifications 打开后台更新检查 (写进 .dsh-market/state.json),
//                       正常停用一次 (对照), 再占住它最后登记的路由 /dsh-market/install 后启用 (路由表中途失败, #1309 的回滚撤掉已登记的路由),
//                       再停用, 然后等过更新计时器的 30 秒首检. 看 fiber、路由、进程级状态; 事后由 run-recheck-misc.sh 查
//                       .dsh-market/log.ndjson 在停用之后还有没有被写 (configurePersistentLog 未还原 + 计时器未停 的合成可见效果)
//   rl-misc-market-ctl  同上但不占路由: 第二次启用正常, 再正常停用, 同样等 40 秒. 对照组
import fs from 'node:fs'

const out = (name, steps) => fs.writeFileSync(new URL(`./scenarios/${name}.json`, import.meta.url), JSON.stringify(steps, null, 1) + '\n')
const start = [{ op: 'settle' }, { op: 'wait', ms: 4000 }]

{
  const W = 'wallpaper-engine'
  const look = (label, probe) => [
    { op: 'fibers', id: W, label },
    { op: 'routes', prefix: '/wallpaper-engine', label },
    { op: 'route', path: '/diag', label },
    { op: 'get', path: `/diag?msg=${probe}`, label: `${label} 根路径上报` },
    { op: 'get', path: '/wallpaper-engine/diag-log', label: `${label} 插件读回的诊断` },
  ]
  out('rl-misc-wallpaper', [
    ...start,
    ...look('装上后 (对照, /diag 未被占)', 'rl-probe-root-ctl'),
    { op: 'disable', id: W }, { op: 'settle' },
    { op: 'squat', path: '/diag' },
    { op: 'enable', id: W }, { op: 'settle' }, { op: 'wait', ms: 3000 },
    ...look('/diag 被占时启用', 'rl-probe-root-squatted'),
    { op: 'get', path: '/wallpaper-engine/diag?msg=rl-probe-base', label: '/diag 被占时 前缀路径上报 (对照)' },
    { op: 'get', path: '/wallpaper-engine/diag-log', label: '/diag 被占时 前缀上报后读回' },
    { op: 'unsquat', path: '/diag' }, { op: 'settle' }, { op: 'wait', ms: 1000 },
    ...look('占位撤走后', 'rl-probe-root-unsquatted'),
    { op: 'disable', id: W }, { op: 'settle' }, { op: 'enable', id: W }, { op: 'settle' }, { op: 'wait', ms: 3000 },
    ...look('插件重启后', 'rl-probe-root-restarted'),
    { op: 'done' },
  ])
}

{
  const M = 'dsh-market'
  const look = (label) => [
    { op: 'fibers', id: M, label, errorChars: 300 },
    { op: 'routes', prefix: '/dsh-market', label },
    { op: 'proc', label },
  ]
  const market = (squat) => [
    ...start,
    { op: 'browserAuth', label: '浏览器 cookie' },
    { op: 'webPost', path: '/dsh-market/update-notifications', body: { enabled: true }, label: '打开后台更新检查' },
    ...look('装上后 (更新检查已打开)'),
    { op: 'disable', id: M }, { op: 'settle' }, { op: 'wait', ms: 1000 },
    ...look('第一次正常停用后'),
    ...(squat ? [{ op: 'squat', path: '/dsh-market/install' }] : []),
    { op: 'enable', id: M }, { op: 'settle' }, { op: 'wait', ms: 2000 },
    ...look(squat ? '/dsh-market/install 被占时启用' : '再启用 (不占路由)'),
    { op: 'disable', id: M }, { op: 'settle' }, { op: 'wait', ms: 1000 },
    ...look('再停用后'),
    { op: 'wait', ms: 29000 },
    { op: 'pgrep', match: 'pnpm|npm |git ', label: '再停用约 31 秒后 (计时器首检时刻附近)' },
    { op: 'wait', ms: 12000 },
    ...look('再停用约 43 秒后'),
    { op: 'done' },
  ]
  out('rl-misc-market', market(true))
  out('rl-misc-market-ctl', market(false))
}
