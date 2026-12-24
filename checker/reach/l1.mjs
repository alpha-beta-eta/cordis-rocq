// L1 (theories/Reach.v 的 reach_L1, docs/properties/LOCALITY.md) 在真实 Cordis 上: 在落定的状态施加一个输入, 落定以后,
// 波及集外的 fiber 记录不变、目标不变、没有走过生命周期步.
//
// 波及集照 Reach.ConeN: 种子 n0; 依赖某个键的 fiber, 而这个键由已波及的 fiber (或它的子孙) 提供; 已波及 fiber 的子 fiber;
// 执行中新建的 fiber 都算已波及 (InZ). 演算里"可能提供"是组件表上的静态声明, Cordis 没有, 这里取输入前后实际观察到的
// 提供 (provisions) 作近似. 于是报出的每一个都是: 它依赖的键上没有任何已波及的 fiber 提供过, 它自己却动了.
//
// "动了": 输入以后走过 _reload 或 _unload (演算的生命周期步), 或 epoch 变了 (目标变了), 或状态、committed (视图) 变了,
// 或被处置. 另记 _refresh 的调用次数 (论文算法 3 只对 inject 含变动键的 fiber 调 refresh): 没有效果的 refresh 不违反 L1,
// 单独报出.

const COUNTERS = new WeakMap() // fiber -> { reload, unload, epoch, refresh }
let patched = null

function count(f, k) {
  const c = COUNTERS.get(f) ?? { reload: 0, unload: 0, epoch: 0, refresh: 0 }
  c[k]++
  COUNTERS.set(f, c)
}

// 在 Fiber 原型上计数. 两个版本 (上游与 dsh 自带) 都有这四个方法.
function patch(Fiber) {
  if (patched === Fiber.prototype) return
  const P = Fiber.prototype
  const wrap = (name, k, pre) => {
    const orig = P[name]
    P[name] = function (...args) { if (!pre || pre.call(this, ...args)) count(this, k); return orig.apply(this, args) }
  }
  wrap('_reload', 'reload')
  wrap('_unload', 'unload')
  wrap('_refresh', 'refresh')
  wrap('_setEpoch', 'epoch', function (epoch) { return epoch !== this._runner?.epoch })
  patched = P
}

// 所有 fiber: 上游是 root[Context.components], dsh 自带的旧版是 root.registry
export function allFibers(root) {
  const reg = root.registry ?? root[Object.getOwnPropertySymbols(root).find((s) => String(s).includes('components'))]
  const out = []
  for (const runtime of reg.values()) for (const f of runtime.fibers ?? []) out.push(f)
  return out.filter((f) => f.uid !== 0)
}

const stateOf = (f) => f._state ?? f.state
const parentOf = (f) => (f.parent?.fiber && f.parent.fiber !== f ? f.parent.fiber : null)
const provides = (f) => new Set([...(f.provisions ?? [])].map((i) => i.name))
const view = (f) => JSON.stringify(Object.entries(f.committed ?? {}).map(([k, i]) => [k, i?.uid]).sort())
const label = (f) => `${f.runtime?.name || f.runtime?.callback?.name || 'anonymous'}#${f.uid}`

// 进行中的阶段: 上游是私有的 _inertia, dsh 自带的旧版是公开的 inertia
const inertia = (f) => f._inertia ?? f.inertia

// 等到没有 fiber 在进行中的阶段, 再多等几轮计时器
export async function settle(root, ms = 5) {
  for (let i = 0; i < 200; i++) {
    const busy = allFibers(root).filter(inertia)
    if (!busy.length) { await new Promise((r) => setTimeout(r, ms)); if (!allFibers(root).some(inertia)) return }
    else await Promise.race([Promise.allSettled(busy.map(inertia)), new Promise((r) => setTimeout(r, ms))])
  }
  throw new Error('did not settle')
}

export function l1Monitor(root) {
  patch(root.fiber.constructor)
  let before = null
  return {
    // 落定状态上的快照 (γ0); 计数清零
    mark() {
      before = new Map()
      for (const f of allFibers(root)) {
        COUNTERS.delete(f)
        before.set(f, { state: stateOf(f), view: view(f), provides: provides(f), inject: Object.keys(f.inject ?? {}), parent: parentOf(f), uid: f.uid })
      }
    },
    // 落定以后: seed 是输入作用的 fiber (插入时是新 fiber, 也可以不给, 新 fiber 都算已波及)
    check(seed) {
      const now = allFibers(root)
      const fresh = now.filter((f) => !before.has(f))
      // dsh 自带的旧版 root.plugin() 返回的句柄不是注册表里的那个对象, 按 uid 认
      const seedF = seed && ([...before.keys(), ...now].find((f) => f === seed) ?? [...before.keys(), ...now].find((f) => f.uid === seed.uid))
      const reached = new Set([...fresh, ...(seedF ? [seedF] : [])])
      const everyone = [...new Set([...before.keys(), ...now])]
      const provided = (f) => new Set([...(before.get(f)?.provides ?? []), ...provides(f)])
      const injects = (f) => before.get(f)?.inject ?? Object.keys(f.inject ?? {})
      // 闭包: 子 fiber, 与依赖已波及者提供的键的 fiber
      let grew = true
      while (grew) {
        grew = false
        const keys = new Set([...reached].flatMap((f) => [...provided(f)]))
        for (const f of everyone) {
          if (reached.has(f)) continue
          const p = before.get(f)?.parent ?? parentOf(f)
          if ((p && reached.has(p)) || injects(f).some((k) => keys.has(k))) { reached.add(f); grew = true }
        }
      }
      const violations = [], refreshed = [], unsettled = []
      for (const [f, b] of before) {
        if (reached.has(f)) continue
        // L1 要求起点落定: 打快照时还在 LOADING、UNLOADING 或 UPDATING 的 fiber 单列, 不算违反
        if ([1, 5, 6].includes(b.state)) { unsettled.push(label(f)); continue }
        const c = COUNTERS.get(f) ?? { reload: 0, unload: 0, epoch: 0, refresh: 0 }
        const why = []
        if (!now.includes(f)) why.push('disposed')
        if (c.reload) why.push(`_reload ×${c.reload}`)
        if (c.unload) why.push(`_unload ×${c.unload}`)
        if (c.epoch) why.push(`epoch changed ×${c.epoch}`)
        if (stateOf(f) !== b.state) why.push(`state ${b.state} -> ${stateOf(f)}`)
        if (view(f) !== b.view) why.push('view changed')
        if (why.length) violations.push({ fiber: label(f), why })
        else if (c.refresh) refreshed.push({ fiber: label(f), times: c.refresh })
      }
      return { reached: [...reached].map(label), outside: [...before.keys()].filter((f) => !reached.has(f)).map(label), violations, refreshed, unsettled }
    },
  }
}
