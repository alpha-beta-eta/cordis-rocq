import { Context } from '@deepseek-ai/cordis'
import { FiberEffects } from './vendor/cordis/src/verified/cordis.ts'
const calls = { start: 0, active: 0 }
for (const k of ['start', 'active'] as const) { const f = (FiberEffects.prototype as any)[k]; (FiberEffects.prototype as any)[k] = function (...a: any[]) { calls[k]++; return f.apply(this, a) } }
const names = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']
const tick = () => new Promise(r => setTimeout(r, 50))
const errors: unknown[] = []
process.on('unhandledRejection', e => errors.push(e))

async function scenario(label: string, specs: { name: string, inject: string[], provide: string }[]) {
  const before = { ...(globalThis as any).__vh }
  calls.start = calls.active = 0
  const ctx = new Context()
  ctx.on('internal/error', (e: unknown) => errors.push(e))
  const fibers = specs.map(s => {
    try {
      return ctx.plugin({ name: s.name, inject: s.inject, apply(ctx: any) { ctx.provide(s.provide, { from: s.name }) } })
    } catch (e) { errors.push(e); return undefined }
  })
  await tick(); await tick()
  const after = (globalThis as any).__vh
  console.log(`== ${label}`)
  specs.forEach((s, i) => console.log(`  ${s.name} inject=[${s.inject}] provide=${s.provide}:`,
    fibers[i] ? names[(fibers[i] as any).state] : 'plugin() threw'))
  console.log(`  kernel: wasm instances +${after.instances - before.instances}, vh_dsh_execute calls +${after.execute - before.execute}`)
  console.log(`  FiberEffects.start (edge to providers, command 141) x${calls.start}, active() x${calls.active}`)
  console.log(`  errors: ${errors.length ? errors.splice(0).map(e => String((e as any)?.stack ?? e).split('\n')[0]).join(' | ') : 'none'}`)
  const t0 = after.execute
  await (ctx as any).fiber?.dispose?.()
  await tick()
  console.log(`  after root dispose: states ${fibers.map(f => f ? names[(f as any).state] : '-').join(', ')}; execute +${(globalThis as any).__vh.execute - t0}`)
}

await scenario('control: B injects a (no cycle)', [
  { name: 'A', inject: [], provide: 'a' },
  { name: 'B', inject: ['a'], provide: 'b' },
])
await scenario('cycle: A injects b, B injects a', [
  { name: 'A', inject: ['b'], provide: 'a' },
  { name: 'B', inject: ['a'], provide: 'b' },
])
await scenario('self-cycle: A injects a and provides a', [
  { name: 'A', inject: ['a'], provide: 'a' },
])
