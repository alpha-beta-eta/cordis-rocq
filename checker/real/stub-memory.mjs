// hindsight 要连的记忆服务的替身. 起在宿主的网络命名空间里, 但不属于宿主进程, 宿主被杀以后它还在,
// 才看得出种子进程自己是不是活过了宿主. 由 run.sh 的 HOST_NET_SERVICE 起, 见 run-newround.sh.
//   node stub-memory.mjs <端口> <日志>   任何请求都答空表, 写入记忆 (POST .../memories) 晚答 25 秒; 请求逐行记进日志
import fs from 'node:fs'
import http from 'node:http'
const [port, log] = process.argv.slice(2)
fs.writeFileSync(log, '')
http.createServer((req, res) => {
  fs.appendFileSync(log, `${req.method} ${req.url}\n`)
  req.resume().on('end', () => setTimeout(() => {
    res.setHeader('content-type', 'application/json')
    res.end('{"items":[],"total":0}')
  }, req.method === 'POST' && /\/memories/.test(req.url) ? 25000 : 0))
}).listen(Number(port), '127.0.0.1')
setTimeout(() => process.exit(), 180000)   // 自己退出, 不留在系统里
