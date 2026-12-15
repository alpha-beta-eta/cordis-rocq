// L1 在真实插件上: 每个插件装在 checker 的宿主桩上 (lib/exec.mjs, dsh 自带的 Cordis), 落定后逐个重启默认宿主的
// 每个服务, 最后重启插件自己; 每次查波及集外的 fiber (reach/l1.mjs). 用法 (WSL, node 22, 先 checker/setup.sh):
//   node --import ../register.mjs l1_real.mjs [插件名[@版本]...]          缺省取 reports/scan.json 的全部插件; 结果写到 reports/l1-real.json
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { spawnSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { DEFAULT_HOST } from '../lib/scenarios.mjs'

const here = path.dirname(fileURLToPath(import.meta.url))
const checker = path.join(here, '..')
const names = process.argv.slice(2).length ? process.argv.slice(2)
  : JSON.parse(fs.readFileSync(path.join(checker, 'reports/scan.json'), 'utf8')).rows.map((r) => r.plugin)
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'l1-real-'))
const results = []
const total = { plugins: 0, inputs: 0, outside: 0, violations: 0, refreshed: 0, unsettled: 0 }
for (const name of names) {
  // 目录下有几个版本时取最新的.
  const plugin = name.includes('@', 1) ? name : `${name}@latest`
  const scenario = {
    host: DEFAULT_HOST,
    actions: [
      { op: 'install', plugin, id: 'p' },
      ...DEFAULT_HOST.map((service) => ({ op: 'l1', service })),
      { op: 'l1', id: 'p' },
    ],
  }
  const inF = path.join(tmp, `${plugin}.json`), outF = path.join(tmp, `${plugin}.out.json`)
  fs.writeFileSync(inF, JSON.stringify(scenario))
  const r = spawnSync(process.execPath, ['--import', path.join(checker, 'register.mjs'), path.join(checker, 'lib/exec.mjs'), inF, outF],
    { cwd: checker, encoding: 'utf8', timeout: 600000 })
  if (!fs.existsSync(outF)) { console.log(`${plugin}: exec failed ${r.status} ${r.stderr?.slice(0, 300)}`); continue }
  const out = JSON.parse(fs.readFileSync(outF, 'utf8'))
  const install = out.steps.find((s) => s.op === 'install')
  const rows = out.steps.filter((s) => s.op === 'l1' && s.l1).map((s) => ({ input: s.service ? `restart ${s.service}` : 'restart plugin', ...s.l1 }))
  const v = rows.filter((x) => x.violations.length)
  total.plugins++
  total.inputs += rows.length
  for (const x of rows) { total.outside += x.outside.length; total.violations += x.violations.length; total.refreshed += x.refreshed.length; total.unsettled += x.unsettled.length }
  console.log(`${plugin}: ${install?.error ? 'install error ' + install.error : 'installed'}, ${rows.length} inputs, ${v.length} with violations${rows.some((x) => x.unsettled.length) ? ', unsettled fibers at some start' : ''}`)
  for (const x of v.slice(0, 5)) for (const y of x.violations) console.log(`  ${x.input}: ${y.fiber} ${y.why.join(', ')}`)
  results.push({ plugin, error: install?.error, rows: rows.map(({ input, violations, refreshed, unsettled, outside }) => ({ input, outside: outside.length, violations, refreshed, unsettled })) })
}
fs.writeFileSync(path.join(checker, 'reports/l1-real.json'), JSON.stringify({ total, results }, null, 1) + '\n')
console.log(JSON.stringify(total))
fs.rmSync(tmp, { recursive: true, force: true })
