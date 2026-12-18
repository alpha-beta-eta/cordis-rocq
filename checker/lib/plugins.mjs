// 找到插件的入口文件.
// 名字是 D:\dsh-plugins 下的目录名 (如 dsh-whale-widget, xmanrui__dsh-im), 每个目录下只有一个版本;
// 以 ./ 或 / 开头的名字是本地的测试插件.

import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'

const here = path.dirname(fileURLToPath(import.meta.url))
export const PLUGINS_ROOT = process.env.PLUGINS_ROOT ?? '/mnt/d/dsh-plugins'

export function cmpVersion(a, b) {
  const pa = a.split(/[.-]/), pb = b.split(/[.-]/)
  for (let i = 0; i < Math.max(pa.length, pb.length); i++) {
    const x = pa[i] ?? '', y = pb[i] ?? ''
    const d = /^\d+$/.test(x) && /^\d+$/.test(y) ? Number(x) - Number(y) : x < y ? -1 : x > y ? 1 : 0
    if (d) return d
  }
  return 0
}

export function resolvePlugin(name) {
  if (name.startsWith('./') || name.startsWith('/')) {
    const main = path.resolve(here, '..', name)
    return { main, label: name, version: 'local' }
  }
  // name@version 指定版本; 否则目录下须恰好一个版本.
  const at = name.lastIndexOf('@')
  const want = at > 0 ? name.slice(at + 1) : undefined
  if (want) name = name.slice(0, at)
  const dir = path.join(PLUGINS_ROOT, name)
  // 只认版本号目录; 有的插件目录下还留着上一轮审计解压的 package/.
  let versions = fs.readdirSync(dir).filter(v => /^\d+\.\d+\.\d+/.test(v))
  if (want === 'latest') versions = versions.sort(cmpVersion).slice(-1)
  else if (want) versions = versions.filter(v => v === want)
  if (versions.length !== 1) throw new Error(`${name}: expected one version under ${dir}, found ${versions.join(', ')}`)
  const pkgDir = path.join(dir, versions[0], 'package')
  const pkg = JSON.parse(fs.readFileSync(path.join(pkgDir, 'package.json'), 'utf8'))
  let main = pkg.exports?.['.']?.import ?? pkg.exports?.['.']?.default ?? (typeof pkg.exports?.['.'] === 'string' ? pkg.exports['.'] : undefined) ?? pkg.main ?? 'index.js'
  main = path.join(pkgDir, main)
  return { main, label: `${pkg.name}@${pkg.version}`, version: pkg.version }
}
