// 用法 (仓库根目录下): node --no-warnings --import ./edsl/register.mjs <脚本>
// 在 checker 的加载钩子 (checker/register.mjs, 把 cordis 与 @deepseek-ai/cordis 映射到 dsh 带的那份或 CORDIS_ENTRY 指的源码)
// 之上, 记下所用 Cordis 的身份: 包名、版本号、入口、来源。runtime/cordis.js 据此查版本表、核对代际指纹,
// 不认得或对不上就拒绝 (edsl/FREER.md 第 28 节)。checker/ 封存, 不改它, 身份在这里补。
//
// 版本号取自 package.json:
//   - CORDIS_ENTRY: 从入口所在目录往上找第一个 package.json, 它的 name 必须是 cordis 或 @deepseek-ai/cordis。
//   - dsh 带的那份: checker/setup.sh 只复制了源码, 来源提交记在 checker/.vendor/SOURCE; package.json 从 dsh 仓库的
//     同一个提交里取 (git show), 不读工作区, 以免 dsh 后来升了版本而 .vendor 还是旧的。
import '../checker/register.mjs'
import { vendored, DSH_ROOT } from '../checker/hooks.mjs'
import { readFileSync, existsSync } from 'node:fs'
import { execFileSync } from 'node:child_process'
import path from 'node:path'

const NAMES = ['cordis', '@deepseek-ai/cordis']
const entry = vendored.cordis
const git = (dir, ...args) => execFileSync('git', ['-C', dir, ...args], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] })

function fromEntry() {
  for (let dir = path.dirname(entry); ; dir = path.dirname(dir)) {
    const f = path.join(dir, 'package.json')
    if (existsSync(f)) {
      const pkg = JSON.parse(readFileSync(f, 'utf8'))
      if (!NAMES.includes(pkg.name)) throw new Error(`edsl/register.mjs: ${f} 的 name 是 ${pkg.name}, 不是 Cordis`)
      let source = dir
      try {
        source = `${dir} ${git(dir, 'log', '-1', '--format=%h').trim()}${git(dir, 'status', '--porcelain', '--', '.').trim() ? ' (工作区有改动)' : ''}`
      } catch {}
      return { pkg, source }
    }
    if (path.dirname(dir) === dir) throw new Error(`edsl/register.mjs: ${entry} 之上找不到 package.json`)
  }
}

function fromVendor() {
  const file = new URL('../checker/.vendor/SOURCE', import.meta.url)
  const [, commit] = readFileSync(file, 'utf8').trim().split(/\s+/)
  if (!/^[0-9a-f]{40}$/.test(commit ?? '')) throw new Error('edsl/register.mjs: checker/.vendor/SOURCE 里没有提交号, 重跑 sh checker/setup.sh')
  const pkg = JSON.parse(git(DSH_ROOT, 'show', `${commit}:vendor/cordis/package.json`))
  return { pkg, source: `deepseek-harness ${commit.slice(0, 7)} 的 vendor/cordis (复制在 checker/.vendor/cordis)` }
}

const { pkg, source } = process.env.CORDIS_ENTRY ? fromEntry() : fromVendor()
globalThis[Symbol.for('cordis-edsl.cordis')] = Object.freeze({ name: pkg.name, version: pkg.version, entry, source })
