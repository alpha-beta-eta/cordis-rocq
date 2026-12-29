// 用法 (WSL, edsl/ 下): node test/pack.mjs   (要 racket; 真实的 Cordis 取 CORDIS_PKG, 默认 dsh-host-03 试验台装的 @deepseek-ai/cordis)
// 打包 (pack.mjs): 起点项目 template/ 复制到仓库外, 打包, 它自己的测试在包上通过; 该拒绝的都拒绝, 而且不动已有的输出.
import { spawn } from 'node:child_process'
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { fileURLToPath } from 'node:url'

const EDSL = path.dirname(path.dirname(fileURLToPath(import.meta.url)))
const PKG = process.env.CORDIS_PKG ?? path.join(os.homedir(), '.cache/cordis-check/dsh-host-03/node_modules/@deepseek-ai/cordis')
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-pack-'))
process.on('exit', () => fs.rmSync(tmp, { recursive: true, force: true }))
// 不带 check.sh 或外层设的开关: 包要在普通的进程里就能用
const env = Object.fromEntries(Object.entries(process.env).filter(([k]) => !/^(EDSL_|CORDIS_ENTRY|NODE_OPTIONS)/.test(k)))
env.PATH += `${path.delimiter}${path.join(os.homedir(), '.cache/cordis-check/node-v24.22.3-linux-x64/bin')}` // 系统没有 npm 时用 checker 的那份
const exec = (cmd, args, cwd) => new Promise((resolve, reject) => {
  const p = spawn(cmd, args, { cwd, env })
  p.on('error', reject)
  let text = ''
  for (const s of [p.stdout, p.stderr]) s.on('data', (d) => { text += d })
  p.on('close', (code) => resolve({ code, text }))
})
const node = (args, cwd) => exec(process.execPath, args, cwd)
let n = 0
// 起点项目的一份拷贝, edit 改它
function project(edit = () => {}) {
  const dir = path.join(tmp, `p${++n}`)
  fs.cpSync(path.join(EDSL, 'template'), dir, { recursive: true, filter: (f) => !/[\\/](dist|node_modules|compiled)$/.test(f) })
  const file = (f) => path.join(dir, f)
  edit({
    dir,
    sub: (f, a, b) => { const s = fs.readFileSync(file(f), 'utf8'); assert.ok(s.includes(a), `${f}: ${a}`); fs.writeFileSync(file(f), s.replace(a, b)) },
    put: (f, s) => { fs.mkdirSync(path.dirname(file(f)), { recursive: true }); fs.writeFileSync(file(f), s) },
    pkg: (o) => fs.writeFileSync(file('package.json'), JSON.stringify({ ...JSON.parse(fs.readFileSync(file('package.json'), 'utf8')), ...o })),
  })
  return dir
}
const pack = (dir) => node([path.join(EDSL, 'pack.mjs'), dir], dir)
const files = (dir) => fs.readdirSync(dir, { recursive: true }).map((f) => f.split(path.sep).join('/')).filter((f) => fs.statSync(path.join(dir, f)).isFile()).sort()

// 正例先单独跑: 它会把 Racket 一侧编译好, 后面并行的就不再写 compiled/
const ok = project()
{
  const r = await pack(ok)
  assert.strictEqual(r.code, 0, r.text)
  const dist = path.join(ok, 'dist')
  // 自足: 包里没有指回仓库或项目目录的路径
  for (const f of files(dist)) if (!f.startsWith('edsl/runtime/')) for (const p of [EDSL, tmp]) assert.ok(!fs.readFileSync(path.join(dist, f), 'utf8').includes(p), `${f} 里有 ${p}`)
  fs.renameSync(dist, path.join(tmp, 'moved')) // 挪走也能用
  fs.renameSync(path.join(tmp, 'moved'), dist)
  console.log('ok - 起点项目在仓库外打包')
}
const linux = { edsl: { platforms: ['linux'] } }
const cases = {
  '起点项目自己的测试在包上通过': async () => {
    fs.mkdirSync(path.join(ok, 'node_modules/@deepseek-ai'), { recursive: true })
    fs.symlinkSync(PKG, path.join(ok, 'node_modules/@deepseek-ai/cordis'))
    const r = await node(['test.mjs'], ok)
    assert.strictEqual(r.code, 0, r.text)
    assert.match(r.text, /5 lifecycle checks/)
  },
  'npm 发布的内容: 有运行时与载荷, 没有测试工具': async () => {
    const r = await exec('npm', ['pack', '--dry-run', '--json', '--silent'], path.join(ok, 'dist'))
    assert.strictEqual(r.code, 0, r.text)
    const got = JSON.parse(r.text)[0].files.map((f) => f.path)
    for (const f of ['index.mjs', 'cordis.patch.yml', 'edsl/runtime/rt.js', 'edsl/hosts/dsh.json', 'edsl/payload/notes.cjs', 'edsl/out/racket/plugin.js']) assert.ok(got.includes(f), `缺 ${f}`)
    assert.ok(!got.some((f) => f.includes('testkit')), '带了测试工具')
  },
  '各平台不同的程序各出一份': async () => {
    const dir = project((p) => {
      p.sub('plugin.rkt', '(spawn notes-page))', '(platform-case [(linux) (spawn notes-page)] [else]))')
      p.sub('plugin.rkt', '(define-plugin notes-page', '(define-plugin notes-page\n  #:platform (linux)')
      p.pkg({ edsl: { platforms: ['linux', 'win32'] } })
    })
    const r = await pack(dir)
    assert.strictEqual(r.code, 0, r.text)
    const got = files(path.join(dir, 'dist'))
    for (const p of ['linux', 'win32']) assert.ok(got.includes(`edsl/out/racket/plugin.${p}.js`))
    assert.match(fs.readFileSync(path.join(dir, 'dist/index.mjs'), 'utf8'), /process\.platform/)
  },
}
const rejects = (what, re, edit) => { cases[`拒绝: ${what}`] = async () => {
  const dir = project((p) => { p.pkg(linux); edit(p) })
  const r = await pack(dir)
  assert.strictEqual(r.code, 1, r.text); assert.match(r.text, re)
  assert.ok(!fs.readdirSync(dir).some((f) => f.startsWith('.edsl-pack-')), '留下了临时目录')
} }
rejects('分析不过', /没有提供 book/, (p) => p.sub('plugin.rkt', '  (provide book (record [store s]))\n', ''))
rejects('载荷有模块级状态', /payload\/notes\.cjs:\d+:\d+: module-state/, (p) => p.sub('payload/notes.cjs', '"use strict";', '"use strict";\nlet count = 0;'))
rejects('载荷不存在', /unresolved/, (p) => fs.rmSync(path.join(p.dir, 'payload/store.cjs')))
rejects('用了没写进 dependencies 的 npm 包', /npm 包 left-pad/, (p) => p.sub('payload/store.cjs', '"use strict";', '"use strict";\nconst pad = require("left-pad"); // payload-lint-allow opaque-module: 测试'))
rejects('依赖别的包的键', /依赖 weather/, (p) => { p.sub('plugin.rkt', '  #:provide (book)', '  #:inject (weather)\n  #:provide (book)') })
rejects('几个根插件而没说装哪个', /2 个没人 spawn/, (p) => p.put('plugin.rkt', '#lang cordis-edsl\n(define-plugin a #:provide (x) (provide x (record)))\n(define-plugin b #:provide (x) (provide x (record)))\n'))
rejects('载荷占了留给运行时的目录名', /留给运行时/, (p) => { fs.renameSync(path.join(p.dir, 'payload'), path.join(p.dir, 'runtime')); const f = path.join(p.dir, 'plugin.rkt'); fs.writeFileSync(f, fs.readFileSync(f, 'utf8').replaceAll('"payload/', '"runtime/')) })
rejects('输出目录里是别人的东西', /不覆盖/, (p) => p.put('dist/mine.txt', 'keep'))
rejects('edsl 里写错字段', /没有字段 platform/, (p) => p.pkg({ edsl: { platform: 'linux' } }))

const names = Object.keys(cases)
const results = await Promise.allSettled(names.map((k) => cases[k]()))
let bad = 0
results.forEach((r, i) => { if (r.status === 'rejected') { bad++; console.log(`not ok - ${names[i]}: ${r.reason.message}`) } else console.log(`ok - ${names[i]}`) })
console.log(bad ? `${bad} 项失败` : `pack: ${names.length + 1} 项通过`)
process.exit(bad ? 1 : 0)
