import { register } from 'node:module'
register('./hooks.mjs', import.meta.url)
// Count kernel calls: wrap every Wasm instance's vh_dsh_execute.
globalThis.__vh = { instances: 0, execute: 0 }
const Inst = WebAssembly.Instance
WebAssembly.Instance = function (m, i) {
  const inst = new Inst(m, i)
  if (!inst.exports.vh_dsh_execute) return inst
  globalThis.__vh.instances++
  const ex = { ...inst.exports }
  const raw = inst.exports.vh_dsh_execute
  ex.vh_dsh_execute = (...a) => { globalThis.__vh.execute++; return raw(...a) }
  return { exports: ex }
}
