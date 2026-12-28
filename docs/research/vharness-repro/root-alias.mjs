// 预加载到宿主进程: 给宿主自己的那份 Cordis 补回 dsh 0.2.3-alpha.1 (提交 1511a6ed44, 2026-11-05) 起去掉的 ctx.root (等于 ctx[Context.root]), 别的都不动.
// 用它的旧插件 (ds-harness-remote 0.6.7, dsh-ops 0.5.5) 在 0.3 宿主上才启动得了. 见 README.
import { createRequire } from 'node:module'
import { realpathSync } from 'node:fs'
import { pathToFileURL } from 'node:url'
const from = createRequire(realpathSync(process.argv[1] ?? import.meta.filename))
let file
try { file = from.resolve('@deepseek-ai/cordis') } catch {}
if (file) {
  const { Context } = await import(pathToFileURL(file).href)
  if (!('root' in Context.prototype)) Object.defineProperty(Context.prototype, 'root', { configurable: true, get() { return this[Context.root] } })
  console.error(`[root-alias] ${file}`)
}
