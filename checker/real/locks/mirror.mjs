// 本地 npm 镜像: plugins.json 里每个包的 tarball, npm 上撤下旧版以后仍能装.
//   node locks/mirror.mjs fetch <目录>          下载全部 tarball, 逐个核对完整性哈希 (已有且核对过的跳过)
//   node locks/mirror.mjs serve <目录> [端口]    当作只读的 registry 起在 127.0.0.1 上 (默认 4873);
//                                               run.sh 前面加 npm_config_registry=http://127.0.0.1:4873/ pnpm_config_registry=同上
import fs from 'node:fs'
import http from 'node:http'
import path from 'node:path'
import zlib from 'node:zlib'
import { createHash } from 'node:crypto'
import { fileURLToPath } from 'node:url'

const here = path.dirname(fileURLToPath(import.meta.url))
const pins = JSON.parse(fs.readFileSync(process.env.PINS ?? path.join(here, 'plugins.json'), 'utf8')).packages
const split = id => { const i = id.lastIndexOf('@'); return [id.slice(0, i), id.slice(i + 1)] }
const fileOf = id => id.replaceAll('/', '__') + '.tgz'
const [cmd, dir, port = '4873'] = process.argv.slice(2)
if (!['fetch', 'serve'].includes(cmd) || !dir) { console.error('usage: mirror.mjs fetch <dir> | serve <dir> [port]'); process.exit(2) }

const matches = (buf, integrity) => {
  const i = integrity.indexOf('-')
  return createHash(integrity.slice(0, i)).update(buf).digest('base64') === integrity.slice(i + 1)
}

if (cmd === 'fetch') {
  fs.mkdirSync(dir, { recursive: true })
  const todo = Object.entries(pins), bad = []
  let bytes = 0
  const worker = async () => {
    for (let e; (e = todo.pop());) {
      const [id, { integrity }] = e, file = path.join(dir, fileOf(id))
      if (fs.existsSync(file) && matches(fs.readFileSync(file), integrity)) { bytes += fs.statSync(file).size; continue }
      const [name, version] = split(id)
      try {
        const r = await fetch(`https://registry.npmjs.org/${name}/-/${name.split('/').at(-1)}-${version}.tgz`)
        if (!r.ok) throw new Error(`HTTP ${r.status}`)
        const buf = Buffer.from(await r.arrayBuffer())
        if (!matches(buf, integrity)) throw new Error('integrity mismatch')
        fs.writeFileSync(file, buf); bytes += buf.length
      } catch (err) { bad.push(`${id}: ${err.message}`) }
    }
  }
  await Promise.all(Array.from({ length: 12 }, worker))
  console.log(`${Object.keys(pins).length - bad.length}/${Object.keys(pins).length} tarballs, ${(bytes / 1e6).toFixed(0)} MB`)
  if (bad.length) { console.error(bad.join('\n')); process.exitCode = 1 }
} else {
  // tarball 里的 package.json: tar 的头是 512 字节一块, 名字在 0-100, 大小 (八进制) 在 124-136.
  const manifest = file => {
    const tar = zlib.gunzipSync(fs.readFileSync(file))
    for (let at = 0; at + 512 <= tar.length;) {
      const str = (from, to) => { const s = tar.toString('utf8', at + from, at + to); const z = s.indexOf('\0'); return z < 0 ? s : s.slice(0, z) }
      const name = str(0, 100)
      if (!name) break
      const size = parseInt(str(124, 136).trim() || '0', 8)
      const plain = tar[at + 156] === 0 || tar[at + 156] === 48   // 普通文件, 不是 pax 头
      if (plain && name.split('/').length === 2 && name.endsWith('/package.json')) return JSON.parse(tar.toString('utf8', at + 512, at + 512 + size))
      at += 512 + Math.ceil(size / 512) * 512
    }
    throw new Error(`${file}: no package.json`)
  }
  const byName = new Map()
  for (const id of Object.keys(pins)) { const [n, v] = split(id); byName.set(n, [...byName.get(n) ?? [], v]) }
  const base = `http://127.0.0.1:${port}`
  http.createServer((req, res) => {
    const p = decodeURIComponent(new URL(req.url, base).pathname).slice(1)
    const send = (code, type, body) => { res.writeHead(code, { 'content-type': type }); res.end(body) }
    if (p.startsWith('-tgz/')) {
      const file = path.join(dir, path.basename(p))
      return fs.existsSync(file) ? send(200, 'application/octet-stream', fs.readFileSync(file)) : send(404, 'text/plain', 'not found')
    }
    const versions = byName.get(p)
    if (!versions) return send(404, 'application/json', '{"error":"not in the mirror"}')
    const vs = Object.fromEntries(versions.map(v => {
      const id = `${p}@${v}`
      return [v, { ...manifest(path.join(dir, fileOf(id))), dist: { integrity: pins[id].integrity, tarball: `${base}/-tgz/${encodeURIComponent(fileOf(id))}` } }]
    }))
    const old = '2026-01-01T00:00:00.000Z'
    send(200, 'application/json', JSON.stringify({ name: p, 'dist-tags': { latest: versions.at(-1) }, versions: vs,
      time: { created: old, modified: old, ...Object.fromEntries(versions.map(v => [v, old])) } }))
  }).listen(Number(port), '127.0.0.1', () => console.log(`mirror of ${Object.keys(pins).length} packages on ${base}/`))
}
