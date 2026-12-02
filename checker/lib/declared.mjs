// 读插件对象自己声明的依赖与提供 (predict.mjs 用): 照 checker 的方式 import 插件入口 (dsh 包映射、TS 转译、
// 找不到的包换成桩), 取默认导出的 inject 与 provide, 按 Cordis 的 Inject.resolve 规范化成名字列表。
// 用法: node --import ./register.mjs lib/declared.mjs <插件名>...   输出 JSON: { 插件名: { inject, provide, error? } }
// 每个插件的模块顶层只在这个子进程里运行一次; 网络与子进程由 probes 的沙箱挡住。
import { pathToFileURL } from 'node:url'
import { resolvePlugin } from './plugins.mjs'
import { blockNetwork } from './probes.mjs'
import { World } from './world.mjs'

const realExit = process.exit.bind(process) // 沙箱会禁用 process.exit
blockNetwork(new World())
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

// Cordis 的 Inject.resolve: 数组是名字表; 对象的键是名字 (值是 intercept 配置)
function injectNames(inject) {
  if (!inject) return []
  if (Array.isArray(inject)) return inject.filter((x) => typeof x === 'string')
  if (typeof inject === 'object') {
    const out = []
    for (let o = inject; o && o !== Object.prototype; o = Object.getPrototypeOf(o))
      for (const k of Object.keys(o)) if (!out.includes(k)) out.push(k)
    return out
  }
  return []
}
const provideNames = (p) => (typeof p === 'string' ? [p] : Array.isArray(p) ? p.filter((x) => typeof x === 'string') : [])

const out = {}
for (const name of process.argv.slice(2)) {
  try {
    const entry = resolvePlugin(name)
    const mod = await import(pathToFileURL(entry.main).href)
    const def = mod.default ?? mod
    // Cordis 只收函数, 或带 apply 方法的对象 (registry.ts 的 Plugin 形状)
    if (typeof def !== 'function' && typeof def?.apply !== 'function') throw new Error('not a Cordis plugin (no apply method)')
    out[name] = {
      entry: entry.label,
      pluginName: typeof def?.name === 'string' ? def.name : null,
      inject: injectNames(def?.inject ?? mod.inject),
      provide: provideNames(def?.provide ?? mod.provide),
    }
  } catch (e) {
    out[name] = { inject: [], provide: [], error: String(e?.message ?? e).slice(0, 200) }
  }
}
process.stdout.write(JSON.stringify(out) + '\n')
realExit(0)
