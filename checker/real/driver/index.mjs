import { createRequire } from 'node:module'
// cordis-check 的真实宿主驱动插件.
//
// 装进一个真实的 dsh profile, 按 CHECK_REAL_SCENARIO 指向的场景文件逐步执行, 结果写到 CHECK_REAL_OUT.
// 它是一个编排者: 通过 ctx.loader 停用, 启用别的条目 (O-Dispose / O-Insert), 用真实的 HTTP 请求
// 探测路由, 读 Cordis 的服务表看服务归谁. 不打补丁, 不注入故障: 故障由真实的撞名触发.
//
// 场景是一个步骤数组, 每步一个对象:
//   { op: 'wait', ms }                    等待
//   { op: 'settle' }                      等 loader 的任务都完成, 再等 500 ms
//   { op: 'disable', id } / { op: 'enable', id }   停用 / 启用一个 loader 条目
//   { op: 'squat', path } / { op: 'unsquat', path } 驱动自己登记 / 撤销一条路由, 用来占住别的插件要用的路径
//   { op: 'get', path, label }            GET 一条路由, 记下状态码与响应体开头
//   { op: 'route', path, label }          读 webServer 内部路由表, 给该路径上的处理器函数编号 (同一函数对象同一编号)
//   { op: 'routes', prefix, label }       路径以 prefix 开头的全部路由与升级路由: 条数与处理器编号
//   { op: 'tools', names, label }         这些名字的工具在全局层上登记了没有
//   { op: 'proc', label }                 进程级状态: globalThis 的键, process 监听器数, dns 解析序, 句柄数
//   { op: 'toolCall', id, name, args?, label }  以 agent id 的身份调用它作用域里看得见的工具 name (相当于模型发起这次工具调用),
//                                         记下结果开头或错误. 只调 tools.get(name, agent) 拿到的定义, 不碰别的
//   { op: 'toolOwner', id, name, label }  agent id 里看得见的 name 是不是全局层上那一个定义 (同一对象), 还是 agent 作用域里另登记的
//   { op: 'agentSay', id, text, ms?, label }  给 agent id 发一条用户消息 (agent.followup), 等它空闲 (最多 ms, 默认 15000);
//                                         宿主没有可达的模型时这一轮会失败, 但 agent/pre-step 等事件照常发出
//   { op: 'pgrep', match, label }         (Linux) /proc 里命令行匹配正则 match 的进程: pid、父 pid、命令行开头 (不含宿主自己)
//   { op: 'squatSection', name } / { op: 'unsquatSection', name }  驱动登记 / 撤销一个提示段, 占住别的插件要用的段名
//   { op: 'sections', prefix, label }     systemPrompt 全局层上以 prefix 开头的段名
//   { op: 'sectionText', prefix, layer?, label }  同上, 外加每段的次序与文本长度 (区分档位一类的文本变化); layer: 'contexts' 看动态上下文
//   { op: 'browserAuth', label }          用这个一次性宿主日志里的启动令牌换浏览器 cookie, 之后的 webPost 带上
//   { op: 'webPost', path, body, label }  经宿主的 HTTP 服务 POST 一个 webServer 路由, 记下状态与回答
//   { op: 'faults', label }              各条目子树里带错误或不在 ACTIVE 的 fiber
//   { op: 'restartEach', names, ms?, label }  插件名在 names 里的条目逐个停用再启用, 记下重启后不在 ACTIVE 的 fiber
//   { op: 'realm', label }               这个 realm 是否已 lockdown (全局 lockdown、harden, 原始对象冻结了没有)
//   { op: 'entryConfig', id, keys, label } 条目配置 (loader 记着的选项) 里的这些键
//   { op: 'fileGrep', path, match, context?, label }  文本文件里含 match 的行 (path 可以 $DSH_HOME 开头)
//   { op: 'services', name, label }       记下服务 name 由哪个插件提供
//   { op: 'fibers', id, label, errorChars?, stack? } 记下条目 id 下所有 fiber 的状态 (错误信息截到 errorChars 个字符, 默认 160;
//   stack 为真时报调用栈而不只是消息)
//   { op: 'entries', match, label }       列出 loader 条目 (id, 插件名, 是否停用); match 是对 id 或插件名的子串过滤
//   { op: 'provider', name, label }       记下服务 name 由哪个 loader 条目提供 (提供者 fiber 往上找到的第一个条目)
//   { op: 'skillProviders', label }       记下 skills 服务全局层上登记的 provider 名
//   { op: 'listeners', event, label }     记下事件 event 上的监听器数, 按所属 loader 条目分组
//   { op: 'graph', label }          记下每个服务的提供者条目, 以及提供者 fiber 链上每层的 inject (服务依赖图)
//   { op: 'epoch', id, label }      记下条目根 fiber 的 epoch (inject 的服务实例 uid); 前后不同即被连带重启过
//   { op: 'indexInject', match, label }   收集一次 webserver/index-inject 表, 记下含 match 的行数
//   { op: 'config', id, merge }     改条目配置 (与现有配置按顶层键浅合并); 只改 volatile 节时热更新
//   { op: 'agentCreate', id }             驱动起一个属主 fiber, 在其中 agentLoop.create(id) (dsh 0.4 起 agents.create) 建一个 agent (与 session);
//                                         agent 归属主 fiber 所有, 建成时发 agent/created
//                                         cwd 给了就作为会话的工作目录 (agentLoop.create 的 meta.cwd); provider、model 给了就作为 AgentOptions
//   { op: 'stubRequests', port, label }   stubServer 至今收到的请求 (按路径去重)
//   { op: 'stubServer', port, json, slow?, label }  在 127.0.0.1:port 上起一个 HTTP 服务, 任何请求都答 200 与 json (slow: {match, ms} 时匹配的请求晚答); 当作插件要连的外部服务
//                                         (宿主在只有回环的网络命名空间里, 外部服务只能这样替身); 记下收到的请求 (方法与路径)
//   { op: 'agentDispose', id }            dispose 属主 fiber: agent 随之注销, 发 agent/disposed
//   { op: 'squatTool', name } / { op: 'unsquatTool', name }  驱动自己在全局层登记 / 撤销一个同名工具;
//                                         用来看插件卸载后 agent 上是否还留着对这个名字的限制
//   { op: 'commands', names, label }      这些名字的斜杠命令在全局层上登记了没有 (commands.find 不带 agent)
//   { op: 'squatCommand', name } / { op: 'unsquatCommand', name }  驱动自己登记 / 撤销一个同名斜杠命令, 占住别的插件要用的名字
//   { op: 'agentTool', id, name, label }  工具 name 在 agent id 的作用域里看不看得见 (tools.get(name, agent)),
//                                         以及全局层上在不在
//   { op: 'fetchRoutes', prefix, label }  connection 的 Fetch 路由表 (rpc-host.ts 的 fetchRoutes) 里路径以 prefix 开头的:
//                                         条数, 路径, fetch 函数的编号
//   { op: 'post', path, body, label }     直接调用 Fetch 路由表里 path 上的 fetch (不经浏览器鉴权), 记下状态码与响应体开头
//   { op: 'squatFetch', path } / { op: 'unsquatFetch', path }  驱动自己登记 / 撤销一条 Fetch 路由, 占住别的插件要用的路径
//   { op: 'projections', keys, label }    sessionProjections 里这些 key 的登记引用数 (0 或没有即未登记)
//   { op: 'qqWait', identifies, ms?, label }  等假 QQ 网关收到第 identifies 次 Identify (见下), 记下次数与连着的 socket 数
//   { op: 'qqChat', user, text, label }   假网关给 bot 下发一条来自 user 的私聊; 等宿主建出 agent (agent/created), 记下它的 id
//   { op: 'qqAsk', user, tag, label }     以最近建出的 agent 调 userQuestions.ask 提一个问题 (题目里带 tag); 假网关收到带 tag 的
//                                         消息就以 user 的身份答 "2"; 记下题目经没经 QQ、回答或错误码
//   { op: 'qqState', label }              假网关的 Identify 次数、socket 数, 以及 userQuestions.ask 是不是被换掉了 (函数名)
//   { op: 'stat', path, label }           文件的 mtime 与距今多久 (path 开头的 $DSH_HOME 换成宿主的 DSH_HOME)
//   { op: 'fds', match, label }           (Linux) 宿主进程打开的文件描述符中目标路径匹配正则 match 的
//   { op: 'sessionArchive', id, label }   以 workspaceRegistry.archiveSession 归档 agent id 的会话, 记住会话 id
//   { op: 'archiveSeed', ids, ageDays, label }  写 dsh-session-archive 的账本 (ids 的归档时间为 ageDays 天前) 与状态 (nextCheckAt 在过去)
//   { op: 'sessionFiles', ids, label }    $DSH_HOME/sessions 下属于这些会话的目录项
//   { op: 'fillDirs', path, count, label } 建 count 个带一个小文件的目录 (让按目录清点变慢)
//   { op: 'waitJsonTime', path, key, offsetMs?, maxMs?, label }  等到 JSON 文件里时间戳 key 加 offsetMs
//   { op: 'readJson', path, keys?, label } 读 JSON 文件 (只取 keys)
//   { op: 'waitUnarchived', ids, any?, maxMs?, label }  等到这些会话都不在 (any: 任一不在) workspaceRegistry 的归档集里 (每 1 ms 看一次)
//   { op: 'now', label }                  记下当前时间
//   { op: 'done' }                        写出结果
//
// 假 QQ 网关在另一个包 (qqgate/, 先于 QQ 插件装, 在 QQ Bot SDK 取 token 之前就听着), 经 globalThis 上的
// Symbol.for('cordis-check.qq-gateway') 交给驱动. 见 qqgate/index.mjs 与 run-qqbot.sh.
//
// 驱动不 inject 任何服务, 每次用到 webServer 时再读: 这样场景可以停用 webServer 的提供者 (服务晚到),
// 而驱动自己不被一起卸载.

import fs from 'node:fs'
import path from 'node:path'

export const name = 'cordis-check-driver'
export const inject = []

const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']

export function apply(ctx) {
  const scenarioFile = process.env.CHECK_REAL_SCENARIO
  const outFile = process.env.CHECK_REAL_OUT
  if (!scenarioFile || !outFile) return
  const steps = JSON.parse(fs.readFileSync(scenarioFile, 'utf8'))
  const log = []
  const qq = globalThis[Symbol.for('cordis-check.qq-gateway')] ?? null // 假 QQ 网关 (见文件头)
  let lastAgent = null
  ctx.on('agent/created', (p) => { lastAgent = p?.agent ?? p }, { global: true })
  const squats = new Map()
  let cookie = null // browserAuth 换来的浏览器 cookie, webPost 与 get 带上
  // 用这个一次性宿主 (/tmp 下, 只有回环) 打在自己日志里的启动令牌换浏览器的 cookie, 与浏览器打开 dsh web 打印的地址相同
  const signIn = async () => {
    const log = fs.readFileSync(path.join(path.dirname(outFile), 'host.log'), 'utf8')
    const token = [...log.matchAll(/[?&]token=([\w-]+)/g)].at(-1)?.[1] // webServer 重启会打出新令牌, 取最后一个
    if (!token) return { note: 'no token in host.log' }
    const res = await fetch(origin() + '/?token=' + token, { redirect: 'manual' })
    cookie = (res.headers.getSetCookie?.() ?? []).map((c) => c.split(';')[0]).join('; ') || null
    return { status: res.status, note: cookie ? 'cookie set' : 'no cookie' }
  }
  const agents = new Map()
  const sessionIds = new Map() // sessionArchive: agent 的键 -> 会话 id
  const stubs = new Map() // stubServer: 端口 -> 收到的请求
  const record = (entry) => {
    log.push({ t: Date.now(), ...entry })
    fs.writeFileSync(outFile, JSON.stringify(log, null, 1))
  }
  const loader = ctx.get('loader')
  // 根 ctx: 沿 fiber 的 parent 走到顶. 不用 ctx.root, 因为 Cordis 4.2 (dsh 0.2.3-alpha) 起读未 inject 的 root 会抛错;
  // 根 fiber 不在任何 runtime 下, 在它的 ctx 上读 registry、reflect、events 不经 inject 检查.
  const rootCtx = (() => { let f = ctx.fiber; for (let n = 0; n < 64 && f.parent?.fiber && f.parent.fiber !== f; n++) f = f.parent.fiber; return f.ctx })()
  const webServer = () => {
    const ws = ctx.get('webServer')
    if (!ws) throw new Error('webServer is not available')
    return ws
  }
  const origin = () => webServer().getOrigin()
  // 服务表中名为 name 的项 (含提供者的 ctx).
  const serviceItems = (name) => {
    const store = rootCtx.reflect.store
    return Reflect.ownKeys(store).map(k => store[k]).filter(i => i.name === name)
  }
  // fiber 所属的 loader 条目: 条目记着自己的 fiber, 沿 parent 往上找.
  const entryOfFiber = (fiber) => {
    const byFiber = new Map([...loader.entries()].filter(e => e.fiber).map(e => [e.fiber.uid, e]))
    for (let f = fiber, n = 0; f && n < 64; f = f.parent?.fiber, n++) {
      const e = byFiber.get(f.uid)
      if (e) return e
    }
    return undefined
  }

  const handlerIds = new WeakMap()
  let nextHandler = 0
  const handlerId = (fn) => {
    if (!fn) return null
    if (!handlerIds.has(fn)) handlerIds.set(fn, `handler#${++nextHandler}`)
    return handlerIds.get(fn)
  }

  const findEntry = (id) => {
    const entry = [...loader.entries()].find(e => e.options.id === id)
    if (!entry) throw new Error(`no loader entry ${id}`)
    return entry
  }

  // 条目 id 对应的 fiber 子树. loader 的条目记着自己的 fiber.
  // errorChars: 错误信息截到多长 (默认 160; 改写的引擎核对清单失败时整份报出来, 量结构时给大一些)
  const entryFibers = (id, errorChars = 160, stack = false) => {
    const entry = [...loader.entries()].find(e => e.options.id === id)
    if (!entry?.fiber) return { entry: entry ? 'no fiber' : 'no entry', disabled: entry?.options.disabled }
    const out = []
    const seen = new Set()
    const walk = (fiber, depth) => {
      if (!fiber || seen.has(fiber) || depth > 6) return
      seen.add(fiber)
      // 失败的原因: 4.2 记在 _error; 换上 fork 核心的兼容包 (deepseek-harness 本地分支 fork-core) 记在快照的 reason
      const err = fiber._error ?? (fiber.snapshot?.state === 'FAILED' ? fiber.snapshot.reason : undefined)
      out.push(`${'  '.repeat(depth)}${fiber.name} ${STATES[fiber.state] ?? fiber.state}${err ? `: ${String((stack ? err.stack : err.message) ?? err).slice(0, errorChars)}` : ''}`)
      for (const runtime of rootCtx.registry.values()) {
        for (const child of runtime.fibers ?? []) if (child.uid != null && child.parent?.fiber?.uid === fiber.uid) walk(child, depth + 1)
      }
    }
    walk(entry.fiber, 0)
    return { disabled: entry.options.disabled ?? false, fibers: out }
  }

  const run = async () => {
    for (const step of steps) {
      try {
        switch (step.op) {
          case 'wait': await new Promise(r => setTimeout(r, step.ms)); break
          case 'settle':
            await loader.await?.()
            await new Promise(r => setTimeout(r, 500))
            break
          // bundle 组合出的树按嵌套路径寻址, loader.update(id) 找不到; 直接对条目对象 update,
          // 与 loader.update 走同一条 dispose / init 路径, 只是不写回配置文件.
          case 'disable': await findEntry(step.id).update({ disabled: true }); record({ op: 'disable', id: step.id }); break
          case 'enable': await findEntry(step.id).update({ disabled: null }); record({ op: 'enable', id: step.id }); break
          case 'squat': {
            const dispose = webServer().register({ kind: 'exact', path: step.path, handler: (req, res) => { res.writeHead(418); res.end('cordis-check-driver squat') } })
            squats.set(step.path, dispose)
            record({ op: 'squat', path: step.path })
            break
          }
          case 'unsquat': squats.get(step.path)?.(); squats.delete(step.path); record({ op: 'unsquat', path: step.path }); break
          case 'get': {
            // dsh 0.3 起插件路由也要登录 (没有 cookie 是 401); 0.2.2 不要. 遇到 401 先换 cookie 再取一次;
            // webServer 重启后旧 cookie 作废, 也是 401, 同样重换
            const get = () => fetch(origin() + step.path, cookie ? { headers: { cookie } } : {})
            let res = await get()
            if (res.status === 401 && (await signIn()).note === 'cookie set') res = await get()
            const body = (await res.text()).slice(0, 120)
            record({ op: 'get', label: step.label, path: step.path, status: res.status, body })
            break
          }
          case 'route': {
            // WebServer 的 exact / prefixes 是 TS 的 private 字段, 运行时可读 (host/webserver/src/index.ts).
            const ws = serviceItems('webServer')[0]?.value
            if (!ws) { record({ op: 'route', label: step.label, path: step.path, registered: false, handler: null, note: 'no webServer' }); break }
            const route = ws.exact?.get(step.path) ?? ws.prefixes?.get(step.path)
            record({ op: 'route', label: step.label, path: step.path, registered: !!route, handler: handlerId(route?.handler) })
            break
          }
          case 'routes': {
            // 路径以 prefix 开头的全部 exact/prefix 路由与升级路由: 条数, 以及处理器函数的编号集合.
            const ws = serviceItems('webServer')[0]?.value
            if (!ws) { record({ op: 'routes', label: step.label, prefix: step.prefix, note: 'no webServer' }); break }
            const pick = (table) => [...(table?.entries() ?? [])].filter(([p]) => p.startsWith(step.prefix))
            const http = [...pick(ws.exact), ...pick(ws.prefixes)]
            const up = pick(ws.upgrades)
            const ids = (list) => [...new Set(list.map(([, r]) => handlerId(r?.handler)))]
            record({ op: 'routes', label: step.label, prefix: step.prefix, http: http.length, upgrades: up.length, httpHandlers: ids(http).length, upgradeHandlers: ids(up), sample: http.slice(0, 3).map(([p, r]) => `${p} ${handlerId(r?.handler)}`) })
            break
          }
          case 'tools': {
            // 全局层上这些名字的工具登记了没有 (tools.get(name) 不带 scope 即全局层).
            const tools = serviceItems('tools')[0]?.value
            const present = tools ? step.names.filter(n => tools.get(n)) : []
            record({ op: 'tools', label: step.label, present: present.length, of: step.names.length, missing: step.names.filter(n => !present.includes(n)) })
            break
          }
          case 'squatSection': {
            // 驱动自己登记一个提示段, 占住别的插件要用的段名; 0.2.2 重名时 systemPrompt.section 抛错, 0.3 起同名叠放 (后登记的生效).
            const dispose = ctx.get('systemPrompt').section({ name: step.name, order: 0, interpolate: false, text: '' })
            squats.set(`section:${step.name}`, dispose)
            record({ op: 'squatSection', name: step.name })
            break
          }
          case 'unsquatSection': squats.get(`section:${step.name}`)?.(); squats.delete(`section:${step.name}`); record({ op: 'unsquatSection', name: step.name }); break
          case 'sections': {
            // systemPrompt 全局层上名字以 prefix 开头的段 (layers 是 TS 的 private 字段, 运行时可读).
            const sp = serviceItems('systemPrompt')[0]?.value
            const names = sp ? [...sp.layers.global.sections.entries()].map(([n]) => n).filter(n => n.startsWith(step.prefix)) : []
            record({ op: 'sections', label: step.label, prefix: step.prefix, names })
            break
          }
          case 'proc': {
            // 进程级状态 (与 checker 的 probes.mjs 同一组观察): globalThis 的自有键, process 监听器数,
            // dns 解析序, 长命句柄数. 驱动与宿主同一个进程, 所以看到的就是宿主的状态.
            const globals = Reflect.ownKeys(globalThis).map(k => typeof k === 'symbol' ? `Symbol(${k.description})` : k).sort()
            const listeners = Object.fromEntries(['exit', 'beforeExit', 'uncaughtException', 'unhandledRejection', 'warning', 'SIGINT', 'SIGTERM'].map(e => [e, process.listenerCount(e)]))
            const handles = {}
            for (const r of process.getActiveResourcesInfo()) handles[r] = (handles[r] ?? 0) + 1
            record({ op: 'proc', label: step.label, globals, listeners, dns: (await import('node:dns')).getDefaultResultOrder(), handles })
            break
          }
          case 'pgrep': {
            const re = new RegExp(step.match)
            const found = []
            for (const pid of fs.existsSync('/proc') ? fs.readdirSync('/proc').filter(n => /^\d+$/.test(n)) : []) {
              if (Number(pid) === process.pid) continue
              let cmd, stat
              try { cmd = fs.readFileSync(`/proc/${pid}/cmdline`, 'utf8').split('\0').join(' ').trim(); stat = fs.readFileSync(`/proc/${pid}/stat`, 'utf8') } catch { continue }
              if (!cmd || !re.test(cmd)) continue
              const ppid = Number(stat.slice(stat.lastIndexOf(')') + 2).split(' ')[1])
              found.push({ pid: Number(pid), ppid, cmd: cmd.slice(0, 160) })
            }
            record({ op: 'pgrep', label: step.label, match: step.match, host: process.pid, found })
            break
          }
          case 'services': {
            const owners = serviceItems(step.name).filter(i => i.value != null).map(i => i.ctx.fiber.name)
            record({ op: 'services', label: step.label, name: step.name, owners })
            break
          }
          case 'entries': {
            const list = [...loader.entries()]
              .map(e => ({ id: e.options.id, name: e.options.name, disabled: e.options.disabled ?? false, state: e.fiber ? STATES[e.fiber.state] : null }))
              .filter(e => !step.match || String(e.id).includes(step.match) || String(e.name).includes(step.match))
            record({ op: 'entries', label: step.label, entries: list })
            break
          }
          case 'provider': {
            const items = serviceItems(step.name).filter(i => i.value != null)
            const providers = items.map(i => {
              const e = entryOfFiber(i.ctx.fiber)
              return { fiber: i.ctx.fiber.name, entry: e?.options.id ?? null, plugin: e?.options.name ?? null }
            })
            record({ op: 'provider', label: step.label, name: step.name, providers })
            break
          }
          case 'listeners': {
            // 事件 event 上的监听器, 按所属 loader 条目计数.
            const hooks = rootCtx.events._hooks?.[step.event] ?? []
            const counts = {}
            for (const h of hooks) {
              const e = h.ctx?.fiber ? entryOfFiber(h.ctx.fiber) : undefined
              const k = e?.options.id ?? '?'
              counts[k] = (counts[k] ?? 0) + 1
            }
            record({ op: 'listeners', label: step.label, event: step.event, counts })
            break
          }
          case 'skillProviders': {
            const skills = serviceItems('skills').find(i => i.value != null)?.value
            // SkillRegistry 的 layers 与 NamedEntries 的 data 是 TS 的 private 字段, 运行时可读
            // (skill/skill/src/index.ts, core/scope/src/store.ts).
            const names = skills ? [...(skills.layers?.global?.providers?.data?.keys() ?? [])] : null
            record({ op: 'skillProviders', label: step.label, names })
            break
          }
          case 'graph': {
            // 服务依赖图: 每个服务的提供者 fiber 沿 parent 往上到根, 记下每一层 fiber 的 inject.
            // 链上任何一层 inject 的服务被撤走, 提供者都会被卸载 (Fiber._refresh 把 epoch 置为 INACTIVE).
            const store = rootCtx.reflect.store
            const services = []
            for (const k of Reflect.ownKeys(store)) {
              const item = store[k]
              if (item?.value == null || !item.ctx?.fiber) continue
              const chain = []
              for (let f = item.ctx.fiber, n = 0; f && f.runtime && n < 64; f = f.parent?.fiber, n++) {
                chain.push({ fiber: f.name, inject: Object.keys(f.inject ?? {}) })
              }
              const e = entryOfFiber(item.ctx.fiber)
              services.push({ name: item.name, entry: e?.options.id ?? null, plugin: e?.options.name ?? null, chain })
            }
            record({ op: 'graph', label: step.label, services })
            break
          }
          case 'epoch': {
            // 条目根 fiber 的 epoch: 修订号加上每个 inject 的服务实例 uid (Fiber._refresh).
            // 前后不同说明它 inject 的某个服务换了实例, 即它被连带重启过.
            const entry = findEntry(step.id)
            record({ op: 'epoch', label: step.label, id: step.id, epoch: entry.fiber?._runner?.epoch ?? null, inject: Object.keys(entry.fiber?.inject ?? {}) })
            break
          }
          case 'indexInject': {
            // 收集一次 index-inject 表, 记下含 match 的行. webServer 在时走它自己的 collectIndexInjections
            // (host/webserver/src/index.ts:725, 即 emit 一次再返回表); 不在时照同一写法直接 emit.
            // peer 取宿主所有者自己的页面 (remoteAccess 的监听器要读 peer.principal.kind).
            const peer = { principal: { kind: 'owner' } }
            const ws = serviceItems('webServer')[0]?.value
            let table = [], via = 'emit'
            if (typeof ws?.collectIndexInjections === 'function') { table = ws.collectIndexInjections(peer); via = 'webServer' }
            else rootCtx.emit('webserver/index-inject', table, peer)
            const rows = table.filter(r => JSON.stringify(r).includes(step.match ?? ''))
            record({ op: 'indexInject', label: step.label, via, rows: rows.length, total: table.length })
            break
          }
          case 'config': {
            // 改条目的配置: merge 的每个顶层键与现有配置浅合并一层. 只改 volatile 节时 loader 热更新, 不重挂.
            const entry = findEntry(step.id)
            const config = { ...(entry.options.config ?? {}) }
            for (const [k, v] of Object.entries(step.merge)) {
              config[k] = v && typeof v === 'object' && !Array.isArray(v) ? { ...(config[k] ?? {}), ...v } : v
            }
            await entry.update({ config })
            record({ op: 'config', id: step.id, merge: step.merge })
            break
          }
          case 'fibers': record({ op: 'fibers', label: step.label, id: step.id, ...entryFibers(step.id, step.errorChars, step.stack) }); break
          case 'agentCreate': {
            let done
            const made = new Promise((r) => { done = r })
            const owner = ctx.plugin({
              name: `driver-agent-${step.id}`,
              // dsh 0.4 去掉了 agentLoop.create (它只是转给 agents.create), 那里直接调后者; 同步的抛错也要交给 done, 否则驱动一直等
              apply: (c) => {
                const options = step.provider ? { provider: step.provider, model: step.model } : {}, meta = step.cwd ? { cwd: step.cwd } : {}
                const create = async () => {
                  const loop = c.get('agentLoop')
                  if (typeof loop.create === 'function') return loop.create(step.id, options, meta)
                  return (await c.get('agents').create({ sessionId: step.id, agentOptions: options, meta })).agent
                }
                create().then((agent) => done({ agent }), (error) => done({ error }))
              },
            })
            const { agent, error } = await made
            if (error) throw error
            agents.set(step.id, { agent, owner })
            record({ op: 'agentCreate', id: step.id, note: 'created' })
            break
          }
          case 'stubServer': {
            const http = await import('node:http')
            const seen = []
            // slow: { match, ms } 时, 方法加路径匹配正则 match 的请求晚 ms 毫秒才答 (让对端进程在那里多停一会)
            const slow = step.slow ? { re: new RegExp(step.slow.match), ms: step.slow.ms } : null
            const server = http.createServer((req, res) => {
              const line = `${req.method} ${req.url}`
              seen.push(line); req.resume()
              const answer = () => { res.writeHead(200, { 'content-type': 'application/json' }); res.end(JSON.stringify(step.json ?? {})) }
              if (slow?.re.test(line)) setTimeout(answer, slow.ms); else answer()
            })
            await new Promise((r, j) => server.once('error', j).listen(step.port, '127.0.0.1', r))
            ctx.effect(() => () => server.close())
            stubs.set(step.port, seen)
            record({ op: 'stubServer', label: step.label, note: `listening 127.0.0.1:${step.port}` })
            break
          }
          case 'stubRequests': {
            const seen = stubs.get(step.port) ?? []
            const paths = [...new Set(seen.map(x => x.split('?')[0]))]
            record({ op: 'stubRequests', label: step.label, requests: paths, note: `${seen.length} 个请求, ${paths.length} 种 (全部见 out.json)` })
            break
          }
          case 'agentDispose': {
            await agents.get(step.id).owner.dispose()
            agents.delete(step.id)
            record({ op: 'agentDispose', id: step.id })
            break
          }
          case 'squatTool': {
            const dispose = ctx.get('tools').register({
              name: step.name, description: 'cordis-check-driver squat',
              parameters: { type: 'object', properties: {} },
              output: { schema: { type: 'string' }, render: (_a, v) => [{ type: 'text', text: String(v) }] },
              execute: async () => 'squat',
            })
            squats.set(`tool:${step.name}`, dispose)
            record({ op: 'squatTool', name: step.name })
            break
          }
          case 'commands': {
            const commands = serviceItems('commands')[0]?.value
            let present = [], error
            try { present = commands ? step.names.filter(n => commands.find(undefined, n)) : [] } catch (e) { error = String(e?.message ?? e) }
            record({ op: 'commands', label: step.label, present: present.length, of: step.names.length, missing: step.names.filter(n => !present.includes(n)), ...(error ? { error } : {}) })
            break
          }
          case 'squatCommand': {
            const dispose = ctx.get('commands').register({ name: step.name, description: 'cordis-check-driver squat', handler: () => ({ kind: 'success', text: 'squat' }) })
            squats.set(`command:${step.name}`, dispose)
            record({ op: 'squatCommand', name: step.name })
            break
          }
          case 'unsquatCommand': squats.get(`command:${step.name}`)?.(); squats.delete(`command:${step.name}`); record({ op: 'unsquatCommand', name: step.name }); break
          case 'unsquatTool': squats.get(`tool:${step.name}`)?.(); squats.delete(`tool:${step.name}`); record({ op: 'unsquatTool', name: step.name }); break
          case 'toolCall': {
            const tools = ctx.get('tools')
            const agent = agents.get(step.id)?.agent
            if (!agent) throw new Error(`no agent ${step.id}`)
            const def = tools.get(step.name, agent)
            if (!def) { record({ op: 'toolCall', label: step.label, id: step.id, name: step.name, note: '这个 agent 里看不见这个工具' }); break }
            let result, error
            try { result = await def.execute(step.args ?? {}, { agent, signal: new AbortController().signal, callId: `driver-${Date.now()}` }) } catch (e) { error = String(e?.message ?? e) }
            record({ op: 'toolCall', label: step.label, id: step.id, name: step.name, ...(error ? { error } : { note: JSON.stringify(result)?.slice(0, 200) }) })
            break
          }
          case 'toolOwner': {
            const tools = ctx.get('tools')
            const agent = agents.get(step.id)?.agent
            const scoped = agent ? tools.get(step.name, agent) : undefined
            const global = tools.get(step.name)
            record({ op: 'toolOwner', label: step.label, id: step.id, name: step.name,
              note: !scoped ? `agent 里看不见${global ? ' (全局有)' : ''}` : scoped === global ? 'agent 里看见的是全局那一个' : `agent 里看见的是另一个定义${global ? ' (全局另有一个)' : ''}` })
            break
          }
          case 'agentSay': {
            const agent = agents.get(step.id)?.agent
            if (!agent) throw new Error(`no agent ${step.id}`)
            const message = Object.freeze({ id: crypto.randomUUID(), role: 'user', content: Object.freeze([Object.freeze({ type: 'text', text: step.text })]), source: Object.freeze({ kind: 'user' }) })
            // 这一轮里会话发出的事件 (只看, 不改) 与 agent/error, 用来看这一轮走到了哪一步
            const events = []
            const offs = [
              ctx.on('session/event', (session, event) => { if (session === agent.session) events.push(event?.type) }, { global: true }),
              ctx.on('agent/error', (p) => { events.push(`agent/error: ${String(p?.error?.message ?? p?.error ?? p).slice(0, 160)}`) }, { global: true }),
            ]
            let sendError
            try { agent.followup(message) } catch (e) { sendError = String(e?.message ?? e) }
            const idle = sendError ? 'send failed' : await Promise.race([agent.whenIdle().then(() => 'idle'), new Promise(r => setTimeout(() => r('timeout'), step.ms ?? 15000))])
            await new Promise(r => setTimeout(r, 500))
            for (const off of offs) off()
            record({ op: 'agentSay', label: step.label, id: step.id, note: `${idle}${sendError ? `: ${sendError}` : ''}, status=${agent.status}; 事件: ${events.join(', ').slice(0, 600) || '(无)'}` })
            break
          }
          case 'agentTool': {
            const tools = ctx.get('tools')
            const agent = agents.get(step.id)?.agent
            // agent 看得见与否按它的工具清单 (模型看到的那份) 判断: 0.2.2 是 definitions(scope), 0.3 是 getAll(scope).
            // 0.3 的 get(name, scope) 不看 restrict, 只作对照记下 (scopedGet)
            const list = agent ? (tools.getAll ?? tools.definitions).call(tools, agent) : null
            record({ op: 'agentTool', label: step.label, id: step.id, name: step.name,
                     scoped: list ? list.some((t) => t.name === step.name) : null,
                     scopedGet: agent ? !!tools.get(step.name, agent) : null, global: !!tools.get(step.name) })
            break
          }
          case 'hooksOf': {
            // 条目 id 的 fiber 子树在各事件上的监听器数 (含元层事件)
            const counts = {}
            for (const [event, hooks] of Object.entries(rootCtx.events._hooks ?? {})) {
              const n = (hooks ?? []).filter(h => h.ctx?.fiber && entryOfFiber(h.ctx.fiber)?.options.id === step.id).length
              if (n) counts[event] = n
            }
            // detail: 每个 fiber (名字#uid, 父 uid) 上的事件与回调名, 用来对照原插件的源码
            const detail = {}
            if (step.detail) for (const [event, hooks] of Object.entries(rootCtx.events._hooks ?? {})) {
              for (const h of hooks ?? []) {
                const f = h.ctx?.fiber
                if (!f || entryOfFiber(f)?.options.id !== step.id) continue
                const k = `${f.name}#${f.uid}<${f.parent?.fiber?.uid ?? '-'}`
                ;(detail[k] ??= []).push(`${event}:${h.callback?.name || 'anon'}${h.prepend ? '!' : ''}`)
              }
            }
            record({ op: 'hooksOf', label: step.label, id: step.id, counts, ...(step.detail ? { detail } : {}) })
            break
          }
          case 'agentPreset': {
            // agent 的预设: 给了 preset 就先选它 (只在会话还没开始时可选), 再读它实际组合的预设
            const presets = ctx.get('agentPresets')
            const agent = agents.get(step.id)?.agent
            let error
            if (step.preset) try { await presets.select(agent, step.preset) } catch (e) { error = String(e?.message ?? e) }
            let composed
            try { composed = presets?.composedPreset(agent.ctx) } catch (e) { error ??= String(e?.message ?? e) }
            record({ op: 'agentPreset', label: step.label, id: step.id, note: `preset ${composed ?? '(无)'}; 默认 ${presets?.defaultId}`, ...(error ? { error } : {}) })
            break
          }
          case 'diag': {
            // EDSL 改写的引擎诊断 (undeclared、stray 等): step.module 是引擎的绝对路径, 与已装的改写是同一个模块实例
            const m = createRequire(import.meta.url)(step.module)
            const out = {}
            for (const f of step.fns ?? ['undeclared']) out[f] = typeof m[f] === 'function' ? m[f]() : null
            record({ op: 'diag', label: step.label, note: JSON.stringify(out) })
            break
          }
          case 'toolNames': {
            // 可见的工具名 (全局, 或某个 agent 的作用域), 只列匹配 pattern 的
            const tools = serviceItems('tools')[0]?.value
            const agent = step.agent ? agents.get(step.agent)?.agent : undefined
            const re = new RegExp(step.pattern ?? '.')
            let names = [], error
            try { names = (tools?.definitions(agent) ?? []).map(d => d.name).filter(n => re.test(n)).sort() } catch (e) { error = String(e?.message ?? e) }
            record({ op: 'toolNames', label: step.label, agent: step.agent ?? null, names, ...(error ? { error } : {}) })
            break
          }
          case 'fetchRoutes': {
            // HostConnectionService 的 fetchRoutes 是 TS 的 private 字段, 运行时可读 (client-connection 的 rpc-host.ts)
            const conn = serviceItems('connection')[0]?.value
            if (!conn?.fetchRoutes) { record({ op: 'fetchRoutes', label: step.label, prefix: step.prefix, note: 'no connection' }); break }
            const hits = [...conn.fetchRoutes.entries()].filter(([p]) => p.startsWith(step.prefix)).sort(([a], [b]) => a.localeCompare(b))
            record({ op: 'fetchRoutes', label: step.label, prefix: step.prefix, count: hits.length, paths: hits.map(([p]) => p),
              handlers: [...new Set(hits.map(([, r]) => handlerId(r.fetch)))].length })
            break
          }
          case 'post': {
            const route = serviceItems('connection')[0]?.value?.fetchRoutes?.get(step.path)
            if (!route) { record({ op: 'post', label: step.label, path: step.path, registered: false }); break }
            const res = await route.fetch(new Request(origin() + step.path, { method: 'POST', body: JSON.stringify(step.body ?? {}), headers: { 'content-type': 'application/json' } }))
            record({ op: 'post', label: step.label, path: step.path, status: res.status, body: (await res.text()).slice(0, 120) })
            break
          }
          case 'squatFetch': {
            const dispose = ctx.get('connection').fetch.register({ path: step.path, methods: ['POST'], requestBody: 'buffered', fetch: () => new Response('cordis-check-driver squat', { status: 418 }) })
            squats.set(`fetch:${step.path}`, dispose)
            record({ op: 'squatFetch', path: step.path })
            break
          }
          case 'unsquatFetch': squats.get(`fetch:${step.path}`)?.(); squats.delete(`fetch:${step.path}`); record({ op: 'unsquatFetch', path: step.path }); break
          case 'projections': {
            // SessionProjectionRegistry 的 registrations 是 private 字段 (session-projection 的 index.ts)
            const reg = serviceItems('sessionProjections')[0]?.value?.registrations
            record({ op: 'projections', label: step.label, refs: Object.fromEntries(step.keys.map(k => [k, reg?.get(k)?.refs ?? 0])) })
            break
          }
          case 'sectionText': {
            // systemPrompt 全局层上名字以 prefix 开头的段: 文本的长度与开头 (区分档位); 段的值的形状记下键名以便核对
            const sp = serviceItems('systemPrompt')[0]?.value
            const hits = sp ? [...sp.layers.global[step.layer ?? 'sections'].entries()].filter(([n]) => n.startsWith(step.prefix)) : []
            const textOf = (v) => {
              let t = v?.text ?? v?.def?.text ?? v?.definition?.text
              if (typeof t === 'function') { try { t = t() } catch (e) { t = `<throws ${e?.message}>` } }
              return t
            }
            // dsh 0.3 起同名段可叠放: 值是登记的数组 ({ definition }), 后登记的生效; 0.2.2 是单个定义 (重名抛错)
            record({ op: 'sectionText', label: step.label, prefix: step.prefix, sections: hits.map(([n, raw]) => {
              const stack = Array.isArray(raw) ? raw.length : undefined
              const v = Array.isArray(raw) ? raw.at(-1)?.definition : raw
              const t = textOf(v)
              return { name: n, order: v?.order ?? v?.def?.order, ...(stack === undefined ? {} : { stack }), keys: Object.keys(v ?? {}), length: typeof t === 'string' ? t.length : null, head: typeof t === 'string' ? t.slice(0, 60) : String(t) }
            }) })
            break
          }
          case 'webPost': {
            // 经宿主的 HTTP 服务 POST 一个 webServer 路由 (与浏览器同一条路), 记下状态与回答
            const headers = { 'content-type': 'application/json', ...(cookie ? { cookie } : {}) }
            const res = await fetch(origin() + step.path, { method: 'POST', body: JSON.stringify(step.body ?? {}), headers })
            record({ op: 'webPost', label: step.label, path: step.path, sent: step.body, status: res.status, body: (await res.text()).slice(0, 160) })
            break
          }
          case 'browserAuth': {
            // 拿浏览器的 cookie, 之后 webPost 与 get 带上 (插件自己的准入检查要它)
            const r = await signIn()
            record({ op: 'browserAuth', label: step.label, ...(r.status ? { status: r.status, body: '' } : {}), note: r.note })
            break
          }
          case 'entryConfig': {
            // 条目配置里的这些键 (loader 记着的选项, 不是 fiber 的解析结果)
            const config = findEntry(step.id).options.config ?? {}
            record({ op: 'entryConfig', label: step.label, id: step.id, config: Object.fromEntries((step.keys ?? Object.keys(config)).map(k => [k, config[k] ?? null])) })
            break
          }
          case 'qqWait': {
            const end = Date.now() + (step.ms ?? 60000)
            while (qq.identifies < step.identifies && Date.now() < end) await new Promise(r => setTimeout(r, 100))
            record({ op: 'qqWait', label: step.label, identifies: qq.identifies, sockets: qq.sockets.size })
            break
          }
          case 'qqChat': {
            const before = lastAgent
            qq.c2c(step.user, step.text)
            const end = Date.now() + (step.ms ?? 20000)
            while (lastAgent === before && Date.now() < end) await new Promise(r => setTimeout(r, 100))
            record({ op: 'qqChat', label: step.label, user: step.user, agent: lastAgent === before ? null : String(lastAgent?.id ?? lastAgent?.sessionId ?? '?') })
            break
          }
          case 'qqAsk': {
            const uq = ctx.get('userQuestions')
            const question = { id: 'q1', header: 'pick', question: `选哪个 ${step.tag}?`, options: [{ label: 'A', description: 'a' }, { label: 'B', description: 'b' }], multiSelect: false }
            const p = uq.ask({ questions: [question], agent: lastAgent })
            let settled = false
            const outcome = p.then((answer) => ({ answer }), (e) => ({ error: e?.code ?? String(e?.message ?? e).slice(0, 120) }))
            outcome.then(() => { settled = true })
            let viaQQ = false
            const end = Date.now() + 8000
            while (!settled && Date.now() < end) {
              if (qq.sentTo(step.user, step.tag)) { viaQQ = true; qq.c2c(step.user, '2'); break }
              await new Promise(r => setTimeout(r, 50))
            }
            const r = await Promise.race([outcome, new Promise(r => setTimeout(() => r({ error: 'no answer in 10s' }), 10000))])
            record({ op: 'qqAsk', label: step.label, viaQQ, ...r })
            break
          }
          case 'qqState': {
            const uq = ctx.get('userQuestions')
            record({ op: 'qqState', label: step.label, identifies: qq.identifies, sockets: qq.sockets.size, ask: uq?.ask?.name ?? null })
            break
          }
          case 'stat': {
            // 文件的 mtime 与距今多久 (path 开头的 $DSH_HOME 换成宿主的 DSH_HOME); 看别的插件的心跳是否还在刷新它
            const p = step.path.replace(/^\$DSH_HOME/, process.env.DSH_HOME ?? '')
            let note
            try { const s = fs.statSync(p); note = `${step.path} mtime ${s.mtime.toISOString()} (${Date.now() - s.mtimeMs | 0} ms 前)` } catch (e) { note = `${step.path} ${e.code ?? e}` }
            record({ op: 'stat', label: step.label, note })
            break
          }
          case 'fds': {
            // (Linux) 宿主进程打开的文件描述符中, 目标路径匹配正则 match 的
            const re = new RegExp(step.match)
            const hits = []
            for (const fd of fs.existsSync('/proc/self/fd') ? fs.readdirSync('/proc/self/fd') : []) {
              let target; try { target = fs.readlinkSync(`/proc/self/fd/${fd}`) } catch { continue }
              if (re.test(target)) hits.push(`${fd}->${target}`)
            }
            record({ op: 'fds', label: step.label, note: `/${step.match}/: ${hits.length} 个 ${hits.join(' ')}` })
            break
          }
          case 'sessionArchive': {
            // 以宿主的 workspaceRegistry.archiveSession 归档 agent id 的会话 (与用户在侧栏里归档同一个动词); 记住会话 id
            const agent = agents.get(step.id)?.agent
            if (!agent) throw new Error(`no agent ${step.id}`)
            const sid = String(agent.session?.id ?? agent.sessionId ?? agent.id)
            sessionIds.set(step.id, sid)
            const reg = serviceItems('workspaceRegistry').find(i => i.value != null)?.value
            await reg.archiveSession(sid)
            record({ op: 'sessionArchive', label: step.label, id: step.id, note: `${sid}; 归档集 ${reg.archivedSessionIds.length} 个` })
            break
          }
          case 'archiveSeed': {
            // dsh-session-archive 的账本与状态文件 ($DSH_HOME/dsh-session-archive/): ids (sessionArchive 记住的 agent) 的归档时间
            // 写成 ageDays 天前, nextCheckAt 写成过去 (插件 start() 时据此在 2 秒后补跑一次周期). 只在插件停用时写
            const dir = path.join(process.env.DSH_HOME, 'dsh-session-archive')
            fs.mkdirSync(dir, { recursive: true })
            const ledgerFile = path.join(dir, 'archive-ledger.json')
            let ledger = { version: 1, entries: {} }
            try { ledger = JSON.parse(fs.readFileSync(ledgerFile, 'utf8')) } catch {}
            const at = Date.now() - step.ageDays * 86400000
            for (const k of step.ids) ledger.entries[sessionIds.get(k)] = { archivedAt: at, source: 'manual' }
            fs.writeFileSync(ledgerFile, JSON.stringify(ledger))
            fs.writeFileSync(path.join(dir, 'state.json'), JSON.stringify({ version: 1, nextCheckAt: 1 }))
            record({ op: 'archiveSeed', label: step.label, note: `${step.ids.map(k => sessionIds.get(k)).join(' ')} archivedAt=${new Date(at).toISOString()}; nextCheckAt=1` })
            break
          }
          case 'sessionFiles': {
            // $DSH_HOME/sessions 下名字含 ids 各会话 id (去掉 session- 前缀) 的目录项, 以及 sessions 下的顶层项
            const root = path.join(process.env.DSH_HOME, 'sessions')
            const hits = {}
            const walk = (d, depth) => {
              let list = []; try { list = fs.readdirSync(d, { withFileTypes: true }) } catch { return }
              for (const e of list) {
                for (const k of step.ids) { const bare = sessionIds.get(k)?.replace(/^session-/, ''); if (bare && e.name.includes(bare)) (hits[k] ??= []).push(path.relative(root, path.join(d, e.name))) }
                if (e.isDirectory() && depth < 3 && e.name !== 'zz-filler') walk(path.join(d, e.name), depth + 1)
              }
            }
            walk(root, 0)
            let top = []; try { top = fs.readdirSync(root) } catch {}
            record({ op: 'sessionFiles', label: step.label, note: `${step.ids.map(k => `${k}: ${(hits[k] ?? []).join(', ') || '(无)'}`).join('; ')}; sessions/ 顶层: ${top.join(' ')}` })
            break
          }
          case 'fillDirs': {
            // 在 path (开头的 $DSH_HOME 换成宿主的) 下建 count 个各带一个小文件的目录, 让按目录清点的步骤变慢
            const root = step.path.replace(/^\$DSH_HOME/, process.env.DSH_HOME ?? '')
            for (let i = 0; i < step.count; i++) {
              const d = path.join(root, crypto.randomUUID())
              fs.mkdirSync(d, { recursive: true }); fs.writeFileSync(path.join(d, 'x.json'), '{}')
            }
            record({ op: 'fillDirs', label: step.label, note: `${step.path}: ${step.count} 个目录` })
            break
          }
          case 'waitJsonTime': {
            // 等到 JSON 文件 path 里键 key 的时间戳 (毫秒) 加 offsetMs; 用来卡在别的插件的定时器触发之后
            const p = step.path.replace(/^\$DSH_HOME/, process.env.DSH_HOME ?? '')
            const end = Date.now() + (step.maxMs ?? 30000)
            let due
            while (Date.now() < end) {
              try { due = JSON.parse(fs.readFileSync(p, 'utf8'))[step.key] } catch {}
              if (typeof due === 'number' && due > 1 && Date.now() >= due + (step.offsetMs ?? 0)) break
              await new Promise(r => setTimeout(r, 20))
            }
            record({ op: 'waitJsonTime', label: step.label, note: `${step.key}=${due ? new Date(due).toISOString() : due}, 现在 ${new Date().toISOString()}` })
            break
          }
          case 'fileGrep': {
            // 文本文件 path 里含 match 的行 (前后各带 context 行); 用来看 loader 写回磁盘的配置
            const p = step.path.replace(/^\$DSH_HOME/, process.env.DSH_HOME ?? '')
            let lines; try { lines = fs.readFileSync(p, 'utf8').split('\n') } catch (e) { record({ op: 'fileGrep', label: step.label, note: `${step.path}: ${e.code ?? e}` }); break }
            const c = step.context ?? 0, hit = new Set()
            lines.forEach((l, i) => { if (l.includes(step.match)) for (let j = Math.max(0, i - c); j <= Math.min(lines.length - 1, i + c); j++) hit.add(j) })
            record({ op: 'fileGrep', label: step.label, note: `${step.path} 含 ${step.match}: ${hit.size ? [...hit].sort((a, b) => a - b).map(j => lines[j].trim()).join(' | ').slice(0, 900) : '(无)'}` })
            break
          }
          case 'readJson': {
            const p = step.path.replace(/^\$DSH_HOME/, process.env.DSH_HOME ?? '')
            let v; try { v = JSON.parse(fs.readFileSync(p, 'utf8')) } catch (e) { v = { error: String(e.code ?? e) } }
            const pick = step.keys ? Object.fromEntries(step.keys.map(k => [k, v?.[k] ?? null])) : v
            record({ op: 'readJson', label: step.label, note: `${step.path}: ${JSON.stringify(pick).slice(0, 900)}` })
            break
          }
          case 'waitUnarchived': {
            // 每 1 ms 看一次 workspaceRegistry 的归档集, 等到 ids (sessionArchive 记住的 agent) 的会话都不在其中 (被别的插件取消归档)
            const reg = serviceItems('workspaceRegistry').find(i => i.value != null)?.value
            const want = step.ids.map(k => sessionIds.get(k))
            const end = Date.now() + (step.maxMs ?? 30000)
            let left = want
            while (Date.now() < end) {
              const set = new Set(reg.archivedSessionIds)
              left = want.filter(id => set.has(id) || set.has(`session-${id}`))
              if (left.length === 0 || (step.any && left.length < want.length)) break
              await new Promise(r => setTimeout(r, 1))
            }
            record({ op: 'waitUnarchived', label: step.label, note: `${left.length ? `仍在归档集: ${left.join(' ')}` : '都已取消归档'}, 现在 ${new Date().toISOString()}` })
            break
          }
          case 'faults': {
            // 每个条目 (驱动自己除外) 的 fiber 子树里带错误或不在 ACTIVE 的行; 没有就不列
            const out = {}
            for (const e of loader.entries()) {
              if (e.options.name === 'cordis-check-driver' || e.options.disabled) continue
              const lines = (entryFibers(e.options.id, step.errorChars ?? 300).fibers ?? []).filter(l => !/ ACTIVE$/.test(l))
              if (lines.length) out[e.options.id] = lines
            }
            record({ op: 'faults', label: step.label, note: Object.keys(out).length ? JSON.stringify(out) : '(无)' })
            break
          }
          case 'restartEach': {
            // 插件名在 names 里的条目逐个停用、再启用, 记下每个重启后子树里带错误或不在 ACTIVE 的行
            const out = {}
            for (const e of [...loader.entries()].filter(e => step.names.includes(e.options.name))) {
              await e.update({ disabled: true }); await loader.await?.(); await new Promise(r => setTimeout(r, 500))
              await e.update({ disabled: null }); await loader.await?.(); await new Promise(r => setTimeout(r, step.ms ?? 3000))
              out[`${e.options.id}=${e.options.name}`] = (entryFibers(e.options.id, 300).fibers ?? []).filter(l => !/ ACTIVE$/.test(l))
            }
            record({ op: 'restartEach', label: step.label, note: JSON.stringify(out) })
            break
          }
          case 'realm': {
            // 这个 realm 是否已被 SES lockdown: 全局 lockdown/harden 在不在, 原始对象是否冻结
            const frozen = ['Object.prototype', 'Array.prototype', 'Function.prototype', 'Promise']
              .filter(n => Object.isFrozen(n.split('.').reduce((o, k) => o[k], globalThis)))
            record({ op: 'realm', label: step.label, note: `lockdown ${typeof globalThis.lockdown}; harden ${typeof globalThis.harden}; frozen ${frozen.join(' ') || '(none)'}` })
            break
          }
          case 'now': record({ op: 'now', label: step.label, note: new Date().toISOString() }); break
          case 'done': record({ op: 'done' }); break
        }
      } catch (e) {
        record({ op: step.op, error: String(e?.stack ?? e).slice(0, 400) })
      }
    }
  }
  // 不阻塞自己的 apply; 驱动的步骤在宿主启动之后跑.
  const timer = setTimeout(() => { run() }, 0)
  ctx.effect(() => () => clearTimeout(timer))
}
