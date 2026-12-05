// cordis-check 的假 QQ 网关 (真实宿主对照用, 见 ../run-qqbot.sh). 设了 CHECK_QQ_GATEWAY (端口) 时, 模块一加载就在回环上听:
// 取 token (/app/getAppAccessToken)、/gateway、WebSocket 的 Hello/Identify/READY 与心跳, bot 发出的消息记下来.
// 它的包排在 QQ 插件前面装, 所以在 QQ Bot SDK 第一次取 token 之前就听着 (SDK 第一次取 token 失败就不再试).
// 驱动经 globalThis 上的 Symbol.for('cordis-check.qq-gateway') 拿到它: 下发私聊、查发出的消息、数 Identify.
// WebSocket 服务端用 QQ Bot SDK 自己依赖的 ws (从 profile 里装好的 @tencent-connect/dsh-qqbot 往上找).
import { createRequire } from 'node:module'
import fs from 'node:fs'
import path from 'node:path'
import http from 'node:http'

export const name = 'cordis-check-qqgate'
export const inject = []
export function apply() {}

const KEY = Symbol.for('cordis-check.qq-gateway')
if (process.env.CHECK_QQ_GATEWAY && !globalThis[KEY]) globalThis[KEY] = qqGateway(Number(process.env.CHECK_QQ_GATEWAY))

function qqGateway(port) {
  const pkg = fs.realpathSync(path.join(process.env.DSH_HOME, 'profiles', 'web', 'node_modules', '@tencent-connect', 'dsh-qqbot', 'package.json'))
  // 找 SDK 依赖的 ws: 从包 (与 SDK) 的真实目录往上找 node_modules/ws (pnpm 与 npm 的布局都行; SDK 的 exports 不导出
  // package.json, 不经 resolve)
  const up = (dir, rel) => {
    for (let d = dir; ; d = path.dirname(d)) {
      const f = path.join(d, 'node_modules', rel)
      if (fs.existsSync(f)) return fs.realpathSync(f)
      if (path.dirname(d) === d) return null
    }
  }
  const sdk = up(path.dirname(pkg), path.join('@tencent-connect', 'qqbot-nodejs'))
  const ws = (sdk && up(sdk, 'ws')) ?? up(path.dirname(pkg), 'ws')
  if (!ws) throw new Error(`qqGateway: no ws near ${pkg}`)
  const { WebSocketServer } = createRequire(path.join(ws, 'package.json'))(ws)
  const gw = { sockets: new Set(), identifies: 0, posts: [], seq: 0, n: 0 }
  const server = http.createServer(async (req, res) => {
    let body = ''
    for await (const c of req) body += c
    const json = (v) => { res.writeHead(200, { 'content-type': 'application/json' }); res.end(JSON.stringify(v)) }
    if (req.url === '/app/getAppAccessToken') return json({ access_token: 'T', expires_in: 7200 })
    if (req.url.startsWith('/gateway')) return json({ url: `ws://127.0.0.1:${port}/ws` })
    gw.posts.push({ url: req.url, body })
    json({ id: `r${++gw.n}`, timestamp: new Date().toISOString() })
  })
  const wss = new WebSocketServer({ server, path: '/ws' })
  wss.on('connection', (ws) => {
    gw.sockets.add(ws)
    ws.on('close', () => gw.sockets.delete(ws))
    ws.on('message', (data) => {
      const p = JSON.parse(String(data))
      if (p.op === 2) {
        gw.identifies++
        ws.send(JSON.stringify({ op: 0, s: ++gw.seq, t: 'READY', d: { version: 1, session_id: 'sess', user: { id: 'bot', username: 'bot', bot: true }, shard: [0, 1] } }))
      } else if (p.op === 1) ws.send(JSON.stringify({ op: 11 }))
    })
    ws.send(JSON.stringify({ op: 10, d: { heartbeat_interval: 41250 } }))
  })
  server.listen(port, '127.0.0.1')
  return {
    get identifies() { return gw.identifies },
    sockets: gw.sockets,
    c2c(user, content) {
      for (const ws of gw.sockets) {
        const s = ++gw.seq
        ws.send(JSON.stringify({ op: 0, s, t: 'C2C_MESSAGE_CREATE', id: `ev${s}`, d: { id: `m${s}`, author: { id: user, user_openid: user }, content, timestamp: new Date().toISOString() } }))
      }
    },
    sentTo: (user, text) => gw.posts.some((p) => p.url === `/v2/users/${user}/messages` && p.body.includes(text)),
    close() { for (const ws of gw.sockets) ws.terminate(); wss.close(); server.close() },
  }
}
