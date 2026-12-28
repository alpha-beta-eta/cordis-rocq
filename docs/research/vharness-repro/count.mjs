import { appendFileSync } from "node:fs"
const c = { inst: 0, exec: 0 }
const Inst = WebAssembly.Instance
WebAssembly.Instance = function (m, i) {
  const inst = new Inst(m, i)
  if (!inst.exports.vh_dsh_execute) return inst
  c.inst++
  const ex = { ...inst.exports }; const raw = inst.exports.vh_dsh_execute
  ex.vh_dsh_execute = (...a) => { c.exec++; return raw(...a) }
  return { exports: ex }
}
process.on("exit", () => appendFileSync("/tmp/vhcount.log", process.pid + " " + process.argv.slice(1).join(" ").slice(-60) + " inst=" + c.inst + " exec=" + c.exec + "\n"))
