// 测试共用: 所用 Cordis 的代际 (edsl/FREER.md 第 28、29 节) 与按代际的写法。测试只经这里看 Cordis fiber 的状态与内部:
//   STATES[f.state]  状态名 (dsh 一代 state 是数, rc.16 一代是名字本身)
//   FIBER_EVENT      新 fiber 的事件 (dsh 一代 internal/plugin, rc.16 一代 internal/fiber)
//   gone(f)          已处置 (dsh 一代 uid 为 null, rc.16 一代 isDisposed)
//   failure(f)       失败的原因 (dsh 一代 _error, rc.16 一代 _failure.reason)
//   commits(root)    记下被接受的配置更新: dsh 一代是宿主上下文的 internal/commit 事件 (loader 据此写回磁盘);
//                    rc.16 一代没有这个事件, 提交走装插件时给的 fiber 选项 commit 回调, 所以返回的 plug 要替代 root.plugin
import { createRequire } from 'node:module'

const { cordisProfile } = createRequire(import.meta.url)('../runtime/cordis.js')
export const PROFILE = cordisProfile()
export const GEN = PROFILE.generation
// 后端的线 (edsl/FREER.md 第 33、34 节): fork 线跑 freer 程序, 通用线拒绝它们
export const LINE = GEN === 'fork-rc16' ? 'fork' : 'generic'
// 通用线上: toCordis 拒绝 freer 程序 (只看错误信息, 不跑), 测试据此结束
export function rejectsFreer(toCordis, plugin) {
  let err = null
  try { toCordis(plugin) } catch (e) { err = e }
  if (!err || !/run only on the fork line/.test(err.message)) throw new Error(`${plugin.name}: the generic line (${GEN}) should reject a freer program, got ${err ? err.message : 'no error'}`)
}
const DSH = GEN === 'dsh-4.2'
const DSH_STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']
export const STATES = new Proxy({}, { get: (_, s) => (DSH ? DSH_STATES[s] : s) })
export const FIBER_EVENT = DSH ? 'internal/plugin' : 'internal/fiber'
export const gone = (f) => (DSH ? f.uid === null : f.isDisposed)
export const failure = (f) => (DSH ? f._error : f._failure?.reason)
export function commits(root) {
  const seen = []
  if (DSH) {
    root.on('internal/commit', (fiber, config) => { seen.push(config) })
    return { seen, plug: (p, config) => root.plugin(p, config) }
  }
  return { seen, plug: (p, config) => root.plugin(p, config, { commit(config) { seen.push(config) } }) }
}
