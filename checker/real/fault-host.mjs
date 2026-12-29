// 造两个会注入登记错误的宿主, 供 h1.sh 用: 从 dsh-host 造 dsh-host-fault, 从 dsh-host-h1 (contrib-host.mjs --h1) 造 dsh-host-h1-fault.
//   node fault-host.mjs <TOOLS 目录>
// 只改 @deepseek-ai/dsh-host-webserver/lib/index.js 一个文件, 在运行时按环境变量抛出一个不是重名的错误:
//   CHECK_FAULT_PATH=<路径>   webServer.register 第二次登记这条路径时抛错
//   CHECK_FAULT_TAP=<包名>    这个包第二次调用 webServer.tapIndex 时抛错 (按调用栈认)
// "第二次"就是停用以后再启用的那次: 第一次安装正常, 作对照; 第三次起又正常.
import fs from 'node:fs'
import path from 'node:path'
import { execFileSync } from 'node:child_process'

const tools = process.argv[2]
if (!tools) { console.error('usage: node fault-host.mjs <TOOLS dir>'); process.exit(2) }
const REL = 'node_modules/@deepseek-ai/dsh-host-webserver/lib/index.js'
const swap = (text, from, add) => {
  if (text.split(from).length !== 2) throw new Error(`patch anchor not found exactly once:\n${from}`)
  return text.replace(from, () => from + add)
}
for (const [from, to] of [['dsh-host', 'dsh-host-fault'], ['dsh-host-h1', 'dsh-host-h1-fault']]) {
  const src = path.join(tools, from), dst = path.join(tools, to)
  if (!fs.existsSync(dst)) execFileSync('cp', ['-al', src, dst])
  let s = fs.readFileSync(path.join(src, REL), 'utf8')
  s = swap(s, '	register(route) {\n', '		if (route.path === process.env.CHECK_FAULT_PATH && (globalThis.__checkFaultPath = (globalThis.__checkFaultPath ?? 0) + 1) === 2) throw new Error("cordis-check: injected register failure");\n')
  s = swap(s, '	tapIndex(transform) {\n', '		if (process.env.CHECK_FAULT_TAP && new Error().stack.includes(process.env.CHECK_FAULT_TAP) && (globalThis.__checkFaultTap = (globalThis.__checkFaultTap ?? 0) + 1) === 2) throw new Error("cordis-check: injected tapIndex failure");\n')
  const file = path.join(dst, REL)
  fs.rmSync(file)            // 断开硬链接
  fs.writeFileSync(file, s)
  console.log(`patched ${path.relative(tools, file)}`)
}
