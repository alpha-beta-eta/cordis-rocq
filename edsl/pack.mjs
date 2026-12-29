// 打包: 把一个 EDSL 插件生成成自足的 npm 包, 离开这个仓库也能装、能发布 (edsl/REFERENCE.md 1.4).
// 用法: node pack.mjs <项目目录> [--out <目录>]     默认写到 <项目目录>/dist
// 要 racket 在 PATH 上, 以及 checker/setup.sh 装的 TypeScript (lint 用).
//
// 项目目录里要有 package.json; 其中的 "edsl" 一项 (都可省) 说明怎么打包:
//   source     插件模块, 默认 plugin.rkt
//   root       载荷路径相对的目录, 默认项目目录
//   entry      装进 Cordis 的根插件名; 模块里只有一个没人 spawn 的插件时可省
//   platforms  生成哪些平台, 默认 ["linux", "win32", "darwin"]
//   files      载荷运行时读的别的文件 (相对 root)
// 别的字段原样进包 (type、main、exports、files、scripts、devDependencies、edsl 除外).
//
// 包的布局: edsl/ 就是运行时眼里的 edsl/ 目录 (rt.js 按自己的位置解析载荷), 所以生成的 JS 与载荷路径都不必改写:
//   index.mjs  cordis.patch.yml  package.json
//   edsl/runtime  edsl/hosts      运行时与端口表的拷贝
//   edsl/out/racket  edsl/src     生成的 JS 与它的源文件
//   edsl/<载荷路径>               载荷, 连同相对 require 的模块
//   testkit.mjs                   作者用的测试工具 (runtime/testkit.js), 由 .npmignore 排除在发布之外
//
// 每个包带自己的一份运行时, 两份运行时之间不共用键: 所以包里的插件不能依赖别的包导出的 EDSL 键, 这里直接拒绝.
import fs from 'node:fs'
import path from 'node:path'
import { execFileSync, spawnSync } from 'node:child_process'
import { builtinModules, createRequire } from 'node:module'
import { fileURLToPath } from 'node:url'
import { certify, header, parseSexp } from './cert.mjs'

const require = createRequire(import.meta.url)
const EDSL = path.dirname(fileURLToPath(import.meta.url))
const RESERVED = ['runtime', 'hosts', 'out', 'src']
const PLATFORMS = ['linux', 'win32', 'darwin']
const MARK = 'BUILD.json'

class PackError extends Error {}
const fail = (msg) => { throw new PackError(msg) }
const slash = (p) => p.split(path.sep).join('/')
const inside = (dir, f) => { const r = path.relative(dir, f); return r !== '' && r !== '..' && !r.startsWith('..' + path.sep) && !path.isAbsolute(r) }
const write = (f, s) => { fs.mkdirSync(path.dirname(f), { recursive: true }); fs.writeFileSync(f, s) }
const copy = (a, b) => { fs.mkdirSync(path.dirname(b), { recursive: true }); fs.copyFileSync(a, b) }

function run(cmd, args, opts = {}) {
  const r = spawnSync(cmd, args, { encoding: 'utf8', maxBuffer: 1 << 28, ...opts })
  if (r.error) fail(`${cmd} 启动不了: ${r.error.message}`)
  return r
}

// 生成: 每个平台一份; 除文件名外都相同就只留一份. 交回 Map 平台 -> 基名
function generate(source, platforms, tmp, out) {
  // 源文件写 #lang cordis-edsl; collection 临时登记在 tmp 里, 不动用户自己的 Racket 设置
  const env = { ...process.env, PLTADDONDIR: path.join(tmp, 'racket') }
  const link = run('raco', ['link', '--user', '-n', 'cordis-edsl', path.join(EDSL, 'racket')], { env })
  if (link.status !== 0) fail(`raco link 失败:\n${link.stderr}`)
  const make = run('raco', ['make', 'gen.rkt', 'lang.rkt'], { cwd: path.join(EDSL, 'racket'), env })
  if (make.status !== 0) fail(`EDSL 自己编译失败:\n${make.stderr}`)
  const name = path.basename(source, '.rkt')
  const read = (p, ext) => fs.readFileSync(path.join(tmp, 'gen', `${name}.${p}${ext}`), 'utf8')
  for (const p of platforms) {
    const r = run('racket', [path.join(EDSL, 'racket', 'gen.rkt'), '--out', path.join(tmp, 'gen'), source, p], { cwd: path.dirname(source), env })
    if (r.status !== 0) fail(`${path.basename(source)} 在平台 ${p} 上没有通过 (只支持部分平台时, 写 "edsl": { "platforms": [...] }):\n${r.stderr.trim()}`)
  }
  const body = (p) => read(p, '.js').replace(/^\/\/# sourceMappingURL=.*$/m, '') + read(p, '.ast')
  const same = platforms.every((p) => body(p) === body(platforms[0]))
  const kept = same ? [platforms[0]] : platforms
  const base = (p) => (same ? name : `${name}.${p}`)
  for (const p of kept) {
    const map = JSON.parse(read(p, '.js.map'))
    for (const s of map.sources) if (path.posix.basename(s) !== path.basename(source)) fail(`source map 里有别的源文件: ${s}`)
    map.file = `${base(p)}.js`
    map.sources = map.sources.map(() => `../../src/${path.basename(source)}`)
    write(path.join(out, `${base(p)}.js`), read(p, '.js').replace(/^\/\/# sourceMappingURL=.*$/m, `//# sourceMappingURL=${base(p)}.js.map`))
    write(path.join(out, `${base(p)}.js.map`), JSON.stringify(map))
  }
  return { bases: new Map(platforms.map((p) => [p, base(p)])), kept: kept.map((p) => ({ file: path.join(out, `${base(p)}.js`), ast: read(p, '.ast'), analysis: read(p, '.analysis') })) }
}

// 根插件与它要的键
function chooseEntry(asts, wanted) {
  let entry = wanted
  const certs = []
  for (const { ast, analysis } of asts) {
    const cs = certify(ast, analysis)
    const roots = cs.map((c) => c.root)
    if (!entry) {
      if (roots.length !== 1) fail(`模块里有 ${roots.length} 个没人 spawn 的插件 (${roots.join('、')}): 用 "edsl": { "entry": "..." } 指明装哪一个`)
      entry = roots[0]
    }
    const c = cs.find((x) => x.root === entry)
    if (!c) fail(`没有叫 ${entry} 的根插件 (有: ${roots.join('、')})`)
    for (const [k, a] of Object.entries(c.atoms)) if (a.v === '✗') fail(`契约证书 ${k} ✗: ${a.why}`)
    const comps = parseSexp(ast).map(header).filter((h) => c.members.includes(h.name))
    const provided = new Set(comps.flatMap((h) => h.provide))
    for (const h of comps) {
      const ports = h.host ? JSON.parse(fs.readFileSync(path.join(EDSL, 'hosts', `${h.host}.json`), 'utf8')).ports : {}
      const alien = [...h.inject, ...h.optional].filter((k) => !Object.hasOwn(ports, k) && !provided.has(k))
      if (alien.length) fail(`插件 ${h.name} 依赖 ${alien.join('、')}, 它不是宿主的端口, 这个包里也没有人提供. 每个包带自己的运行时, 用不到别的包导出的键`)
    }
    certs.push({ ...c, comps })
  }
  return { entry, certs }
}

const builtins = new Set(builtinModules)
const packageOf = (spec) => spec.split('/').slice(0, spec.startsWith('@') ? 2 : 1).join('/')

export function pack(project, { out = path.join(project, 'dist'), log = () => {} } = {}) {
  project = path.resolve(project)
  out = path.resolve(out)
  const pj = path.join(project, 'package.json')
  if (!fs.existsSync(pj)) fail(`${project} 里没有 package.json`)
  const pkg = JSON.parse(fs.readFileSync(pj, 'utf8'))
  if (!pkg.name || !pkg.version) fail('package.json 要有 name 与 version')
  const opts = pkg.edsl ?? {}
  for (const k of Object.keys(opts)) if (!['source', 'root', 'entry', 'platforms', 'files'].includes(k)) fail(`package.json 的 edsl 里没有字段 ${k}`)
  const source = path.resolve(project, opts.source ?? 'plugin.rkt')
  const root = path.resolve(project, opts.root ?? '.')
  const platforms = opts.platforms ?? PLATFORMS
  if (!Array.isArray(platforms) || !platforms.length || platforms.some((p) => !PLATFORMS.includes(p))) fail(`edsl.platforms 只能取自 ${PLATFORMS.join('、')}`)
  if (!fs.existsSync(source)) fail(`没有插件模块 ${source}`)
  // 只覆盖自己写出的目录
  if (out === project || inside(out, project)) fail(`输出目录 ${out} 包含项目目录`)
  if (fs.existsSync(out) && fs.readdirSync(out).length && !fs.existsSync(path.join(out, MARK))) fail(`${out} 不是空目录, 也不是 pack.mjs 写出的, 不覆盖`)

  fs.mkdirSync(path.dirname(out), { recursive: true })
  const tmp = fs.mkdtempSync(path.join(path.dirname(out), '.edsl-pack-'))
  try {
    const dist = path.join(tmp, 'dist'), inner = path.join(dist, 'edsl')
    const gen = generate(source, platforms, tmp, path.join(inner, 'out', 'racket'))
    const { entry, certs } = chooseEntry(gen.kept, opts.entry)
    copy(source, path.join(inner, 'src', path.basename(source)))

    // 载荷: 与 lint 同一套遍历, lint 有问题就不打包
    const { lint, entriesOf } = require('./lint.js')
    const l = lint(entriesOf(gen.kept.map((k) => k.file)), root)
    if (l.findings.length) fail(`载荷没有通过 lint:\n${l.findings.map((f) => `  ${slash(path.relative(root, f.file))}:${f.line}:${f.col}: ${f.rule}: ${f.msg}`).join('\n')}`)
    const ts = require(path.join(EDSL, '../checker/.tools/typescript/lib/typescript.js'))
    const payloads = [...l.order]
    for (const f of l.order) {
      for (const { fileName: spec } of ts.preProcessFile(fs.readFileSync(f, 'utf8'), true, true).importedFiles) {
        if (/^\.\.?(\/|$)/.test(spec) || spec.startsWith('node:') || builtins.has(spec)) continue
        const name = packageOf(spec)
        if (![pkg.dependencies, pkg.peerDependencies, pkg.optionalDependencies].some((d) => d && Object.hasOwn(d, name))) fail(`载荷 ${slash(path.relative(root, f))} 用了 npm 包 ${name}, package.json 的 dependencies 里没有它`)
      }
    }
    for (const f of opts.files ?? []) {
      const at = path.resolve(root, f)
      if (!fs.existsSync(at) || !fs.statSync(at).isFile()) fail(`edsl.files: 没有文件 ${f}`)
      if (!payloads.includes(at)) payloads.push(at)
    }
    for (const f of payloads) {
      if (!inside(root, f)) fail(`载荷 ${f} 在载荷根目录 ${root} 之外`)
      const rel = path.relative(root, f)
      if (RESERVED.includes(rel.split(path.sep)[0])) fail(`载荷 ${slash(rel)} 放在 ${rel.split(path.sep)[0]}/ 下, 这几个目录名留给运行时: ${RESERVED.join('、')}`)
      copy(f, path.join(inner, rel))
    }

    // 运行时. lab 是测试用的宿主, 不带
    const hosts = [...new Set(certs.flatMap((c) => c.comps.map((h) => h.host)).filter(Boolean))]
    for (const f of fs.readdirSync(path.join(EDSL, 'runtime')))
      if (f.endsWith('.js') && (f !== 'lab.js' || hosts.includes('lab'))) copy(path.join(EDSL, 'runtime', f), path.join(inner, 'runtime', f))
    for (const h of new Set(['dsh', ...hosts])) copy(path.join(EDSL, 'hosts', `${h}.json`), path.join(inner, 'hosts', `${h}.json`))

    write(path.join(dist, 'index.mjs'), indexModule(entry, gen.bases))
    write(path.join(dist, 'testkit.mjs'), TESTKIT)
    write(path.join(dist, '.npmignore'), 'testkit.mjs\nedsl/runtime/testkit.js\n')
    const patch = path.join(project, 'cordis.patch.yml')
    if (fs.existsSync(patch)) copy(patch, path.join(dist, 'cordis.patch.yml'))
    else write(path.join(dist, 'cordis.patch.yml'), `- insert:\n    - id: ${JSON.stringify(entry)}\n      name: ${JSON.stringify(pkg.name)}\n`)
    for (const f of fs.readdirSync(project)) if (/^(readme|license|licence|changelog)(\.|$)/i.test(f) && fs.statSync(path.join(project, f)).isFile()) copy(path.join(project, f), path.join(dist, f))
    const { type: _t, main: _m, module: _mo, exports: _e, files: _f, scripts: _s, devDependencies: _d, edsl: _x, ...rest } = pkg
    write(path.join(dist, 'package.json'), JSON.stringify({
      ...rest, main: 'index.mjs', dsh: { ...rest.dsh, bundle: { ...rest.dsh?.bundle, patch: './cordis.patch.yml' } },
    }, null, 2) + '\n')
    const versions = require('./runtime/cordis-versions.js')
    const build = { entry, platforms, edsl: commit(), cordis: supported(versions), certificate: certs[0].point }
    write(path.join(dist, MARK), JSON.stringify(build, null, 2) + '\n')

    fs.rmSync(out, { recursive: true, force: true })
    fs.renameSync(dist, out)
    log(`${pkg.name}@${pkg.version}: 根插件 ${entry}, ${certs[0].comps.length} 个组件, ${payloads.length} 个载荷文件; 证书: ${certs[0].point}`)
    for (const a of l.allows) log(`  lint 例外 ${slash(path.relative(root, a.file))}:${a.line} ${a.rules.join(',')}: ${a.reason}`)
    log(`写到 ${out}`)
    return { out, build }
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true })
  }
}

function commit() {
  try {
    const git = (...a) => execFileSync('git', ['-C', EDSL, ...a], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'] }).trim()
    return git('rev-parse', '--short', 'HEAD') + (git('status', '--porcelain', '--untracked-files=no', '--', 'runtime', 'racket', 'hosts') ? '+改动' : '')
  } catch { return null }
}
const supported = (v) => Object.entries(v.VERSIONS).filter(([, x]) => x.adapter).map(([k]) => k)

function indexModule(entry, bases) {
  const files = [...new Set(bases.values())]
  const pick = files.length === 1 && bases.size === PLATFORMS.length ? JSON.stringify(`./edsl/out/racket/${files[0]}.js`) : 'file'
  return `// cordis-edsl 的 pack.mjs 生成, 不要手改
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('./edsl/runtime/cordis.js')
${pick === 'file' ? `const file = ${JSON.stringify(Object.fromEntries([...bases].map(([p, b]) => [p, `./edsl/out/racket/${b}.js`])))}[process.platform]
if (!file) throw new Error(${JSON.stringify(`${entry}: 这个包没有为当前平台生成, 只有 ${[...bases.keys()].join('、')}`)})
` : ''}const plugin = toCordis(Object.values(require(${pick})).find((p) => p.name === ${JSON.stringify(entry)}))
export const { name, inject, apply, optional, patient, serial, resume, Config } = plugin
`
}
const TESTKIT = `// 作者用的测试工具, 用法见 cordis-edsl 的 REFERENCE.md 9.5. 要先于插件 import. 不随包发布
import { createRequire } from 'node:module'
export const { createHost, lifecycle } = createRequire(import.meta.url)('./edsl/runtime/testkit.js')
`

if (process.argv[1] && fs.realpathSync(process.argv[1]) === fs.realpathSync(fileURLToPath(import.meta.url))) {
  const args = process.argv.slice(2)
  const i = args.indexOf('--out')
  const out = i >= 0 ? args.splice(i, 2)[1] : undefined
  if (args.length !== 1 || (i >= 0 && !out)) { console.error('用法: node pack.mjs <项目目录> [--out <目录>]'); process.exit(2) }
  try { pack(args[0], { ...(out ? { out } : {}), log: console.log }) } catch (e) {
    if (!(e instanceof PackError)) throw e
    console.error(e.message); process.exit(1)
  }
}
