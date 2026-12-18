# 附录：mini-cordis 运行时源码

这个文件是系列生成到 `src/runtime.ts` 的文学编程源。前面各章的讲解对应这里的各个机制：effect 与 disposer、逆序清理、失败回滚、generator effect、service 与依赖、provider 替换、退出顺序、异步加载和子 fiber。正文里的代码块用来展示逐步演进的片段；最终运行和测试使用的是 tangle 出来的这一份完整实现。

<!-- tangle: src/runtime.ts -->
```ts
export type Disposer = () => void | Promise<void>

export type EffectResult =
  | void
  | Disposer
  | Iterator<Disposer, unknown, unknown>
  | Promise<unknown>

export interface PluginObject {
  name?: string
  inject?: readonly string[]
  apply: (ctx: Context) => EffectResult
}

export type PluginFunction = ((ctx: Context) => EffectResult) & {
  name?: string
  inject?: readonly string[]
}

export type Plugin = PluginFunction | PluginObject

export type FiberState = 'waiting' | 'loading' | 'active' | 'failed' | 'disposed'

const CANCELLED = Symbol('cancelled')

function isThenable(value: unknown): value is PromiseLike<unknown> {
  return value != null && typeof (value as { then?: unknown }).then === 'function'
}

function isIterator(value: unknown): value is Iterator<Disposer, unknown, unknown> {
  return value != null && typeof (value as { next?: unknown }).next === 'function'
}

function chainTasks(tasks: Array<() => void | Promise<void>>): void | Promise<void> {
  let index = 0
  while (index < tasks.length) {
    const result = tasks[index++]()
    if (isThenable(result)) {
      let task = Promise.resolve(result)
      while (index < tasks.length) {
        const next = tasks[index++]
        task = task.then(() => next())
      }
      return task
    }
  }
}

interface EffectRecord {
  dispose: Disposer
  done: boolean
  label: string
}

interface ServiceRecord {
  key: string
  value: unknown
  owner: Fiber
  id: number
}

export class Runtime {
  readonly services = new Map<string, ServiceRecord>()
  readonly fibers = new Set<Fiber>()
  readonly errors: unknown[] = []

  #pending = new Set<Promise<unknown>>()
  #nextServiceId = 1
  #nextContextId = 1

  nextServiceId(): number {
    return this.#nextServiceId++
  }

  nextContextId(): number {
    return this.#nextContextId++
  }

  track<T extends void | Promise<void>>(task: T): T {
    if (!isThenable(task)) return task
    const safe = Promise.resolve(task).then(
      () => {},
      (error) => {
        this.errors.push(error)
      },
    )
    this.#pending.add(safe)
    void safe.finally(() => this.#pending.delete(safe))
    return task
  }

  async settle(): Promise<void> {
    while (this.#pending.size) {
      const batch = [...this.#pending]
      await Promise.allSettled(batch)
    }
  }

  notify(key: string): void | Promise<void> {
    let task: void | Promise<void>
    for (const fiber of [...this.fibers]) {
      if (fiber.state === 'disposed' || !fiber.deps.includes(key)) continue
      let result: void | Promise<void>
      try {
        result = fiber.onServiceChange()
      } catch (error) {
        fiber.recordError(error)
        continue
      }
      if (isThenable(result)) {
        const safe = Promise.resolve(result).catch((error) => {
          fiber.recordError(error)
        })
        task = task ? task.then(() => safe) : safe
      }
    }
    return task
  }

  removeService(record: ServiceRecord): void | Promise<void> {
    if (this.services.get(record.key) !== record) return
    this.services.delete(record.key)
    return this.notify(record.key)
  }
}

export class Fiber {
  readonly id: number
  readonly ctx: Context
  readonly runtime: Runtime
  readonly parent: Fiber | null
  readonly children: Fiber[] = []
  readonly deps: string[]
  readonly apply: ((ctx: Context) => EffectResult) | null
  readonly name: string

  state: FiberState
  error: unknown
  committed = new Map<string, ServiceRecord>()

  #effects: EffectRecord[] = []
  #activation = 0
  #stale = false
  #run: Promise<void> | null = null

  constructor(
    runtime: Runtime,
    parent: Fiber | null,
    apply: ((ctx: Context) => EffectResult) | null,
    deps: string[],
    name: string,
  ) {
    this.runtime = runtime
    this.parent = parent
    this.apply = apply
    this.deps = deps
    this.name = name
    this.id = runtime.nextContextId()
    this.ctx = new Context(runtime, this)
    if (parent === null) {
      this.state = 'active'
    } else {
      this.state = 'waiting'
      runtime.fibers.add(this)
    }
  }

  get effects(): readonly EffectRecord[] {
    return this.#effects
  }

  #depsReady(): boolean {
    return this.deps.every((key) => this.runtime.services.has(key))
  }

  #committedMatches(): boolean {
    return this.deps.every((key) => this.committed.get(key) === this.runtime.services.get(key))
  }

  #assertCanEffect(): void {
    if (this.state === 'disposed') throw new Error('context is already disposed')
    if (this.state !== 'loading' && this.state !== 'active') {
      throw new Error('cannot create effect on inactive context')
    }
    if (this.#stale) throw CANCELLED
  }

  #runRecord(record: EffectRecord): void | Promise<void> {
    if (record.done) return
    record.done = true
    return record.dispose()
  }

  #fillRecord(record: EffectRecord, value: EffectResult | unknown): void {
    if (value == null) {
      record.dispose = () => {}
      return
    }
    if (typeof value === 'function') {
      record.dispose = value as Disposer
      return
    }
    if (isIterator(value)) {
      const disposers: Disposer[] = []
      try {
        while (true) {
          const step = value.next()
          if (step.done) break
          if (typeof step.value !== 'function') {
            throw new TypeError('effect must yield disposers')
          }
          disposers.push(step.value)
        }
      } catch (error) {
        const cleanup = chainTasks(
          disposers
            .slice()
            .reverse()
            .map((disposer) => () => disposer()),
        )
        if (isThenable(cleanup)) this.runtime.track(cleanup)
        throw error
      }
      record.dispose = () =>
        chainTasks(
          disposers
            .slice()
            .reverse()
            .map((disposer) => () => disposer()),
        )
      return
    }
    throw new TypeError('Invalid effect')
  }

  effect(execute: () => EffectResult, label = 'anonymous'): Disposer {
    this.#assertCanEffect()
    const record: EffectRecord = { dispose: () => {}, done: false, label }
    this.#effects.push(record)

    try {
      const value = execute()
      if (isThenable(value)) {
        throw new TypeError('async effect is not supported; await before calling ctx.effect()')
      }
      this.#fillRecord(record, value)
    } catch (error) {
      const index = this.#effects.indexOf(record)
      if (index >= 0) this.#effects.splice(index, 1)
      record.done = true
      throw error
    }

    return () => this.runtime.track(this.#runRecord(record))
  }

  provide(key: string, value: unknown): Disposer {
    return this.effect(() => {
      if (this.runtime.services.has(key)) {
        throw new Error(`service "${key}" is already provided`)
      }
      const record: ServiceRecord = {
        key,
        value,
        owner: this,
        id: this.runtime.nextServiceId(),
      }
      this.runtime.services.set(key, record)
      const notified = this.runtime.notify(key)
      if (isThenable(notified)) this.runtime.track(notified)

      return () => {
        if (this.runtime.services.get(key) !== record) return
        this.runtime.services.delete(key)
        return this.runtime.notify(key)
      }
    }, `provide(${key})`)
  }

  get(key: string): unknown {
    const committed = this.committed.get(key)
    if (committed) return committed.value
    return this.runtime.services.get(key)?.value
  }

  #teardown(): void | Promise<void> {
    const children = this.children.splice(0).reverse()
    const effects = this.#effects.splice(0).reverse()
    const tasks: Array<() => void | Promise<void>> = []
    for (const child of children) tasks.push(() => child.dispose())
    for (const record of effects) tasks.push(() => this.#runRecord(record))
    return chainTasks(tasks)
  }

  #withdrawServices(): void | Promise<void> {
    const records = [...this.runtime.services.values()].filter((record) => record.owner === this)
    for (const record of records) {
      if (this.runtime.services.get(record.key) === record) {
        this.runtime.services.delete(record.key)
      }
    }
    let task: void | Promise<void>
    for (const record of records) {
      const result = this.runtime.notify(record.key)
      if (isThenable(result)) {
        task = task ? task.then(() => result) : result
      }
    }
    return task
  }

  spawn(plugin: Plugin): Context {
    if (this.state === 'disposed') throw new Error('context is already disposed')
    if (this.#stale) throw CANCELLED

    const apply = typeof plugin === 'function' ? plugin : plugin.apply
    if (typeof apply !== 'function') throw new TypeError('plugin must have an apply(ctx) function')
    const deps = [...(plugin.inject ?? [])]
    const name = plugin.name || apply.name || 'anonymous'

    const child = new Fiber(this.runtime, this, apply, deps, name)
    this.children.push(child)
    try {
      const result = child.schedule()
      if (isThenable(result)) this.runtime.track(result)
    } catch (error) {
      const index = this.children.indexOf(child)
      if (index >= 0) this.children.splice(index, 1)
      throw error
    }
    return child.ctx
  }

  #adoptResult(value: EffectResult | unknown): void {
    if (value == null) return
    if (typeof value === 'function' || isIterator(value)) {
      this.effect(() => value as EffectResult, 'plugin result')
      return
    }
    throw new TypeError('Invalid plugin result')
  }

  schedule(): void | Promise<void> {
    if (this.state === 'disposed') return
    if (!this.#depsReady()) {
      this.state = 'waiting'
      return
    }

    this.#activation += 1
    const token = this.#activation
    this.#stale = false
    this.state = 'loading'
    this.committed = new Map(
      this.deps.map((key) => [key, this.runtime.services.get(key)!]),
    )

    let value: EffectResult
    try {
      value = this.apply!(this.ctx)
    } catch (error) {
      return this.#failSync(error, token)
    }

    if (isThenable(value)) {
      const run = this.#finishAsync(value, token)
      this.#run = run
      return this.runtime.track(run)
    }

    try {
      this.#adoptResult(value)
    } catch (error) {
      return this.#failSync(error, token)
    }
    this.state = 'active'
  }

  async #finishAsync(promise: PromiseLike<unknown>, token: number): Promise<void> {
    try {
      const value = await promise
      if (token !== this.#activation || this.state === 'disposed') {
        if (this.state !== 'disposed') this.state = 'waiting'
        return
      }
      this.#adoptResult(value)
      if (token !== this.#activation || this.state === 'disposed') {
        if (this.state !== 'disposed') this.state = 'waiting'
        return
      }
      this.state = 'active'
    } catch (error) {
      if (token !== this.#activation || this.state === 'disposed') {
        if (this.state !== 'disposed') this.state = 'waiting'
        return
      }
      const cleanup = this.#teardown()
      if (isThenable(cleanup)) await cleanup
      this.state = 'failed'
      this.recordError(error)
    }
  }

  #failSync(error: unknown, _token: number): void | Promise<void> {
    this.#stale = true
    const cleanup = this.#teardown()
    const finish = () => {
      this.state = 'failed'
      this.recordError(error)
      throw error
    }
    if (isThenable(cleanup)) return cleanup.then(finish, finish)
    return finish()
  }

  recordError(error: unknown): void {
    if (this.error === error) return
    this.error = error
    this.runtime.errors.push(error)
  }

  onServiceChange(): void | Promise<void> {
    if (this.state === 'disposed') return

    if (this.state === 'active' || this.state === 'loading') {
      if (this.#depsReady() && this.#committedMatches()) return
      const result = this.deactivate()
      if (isThenable(result)) return result.then(() => this.#afterDeactivate())
      return this.#afterDeactivate()
    }

    if (this.state === 'waiting') {
      return this.#afterDeactivate()
    }
  }

  #afterDeactivate(): void | Promise<void> {
    if (this.state === 'disposed') return
    if (this.#depsReady()) return this.schedule()
    this.state = 'waiting'
    this.committed.clear()
  }

  deactivate(): void | Promise<void> {
    if (this.state === 'disposed' || this.state === 'waiting') return
    const wasLoading = this.state === 'loading'
    const run = this.#run
    this.#activation += 1
    this.#stale = true

    const finish = () => {
      this.#run = null
      const cleanup = this.#teardown()
      const after = () => {
        this.committed.clear()
        if (this.state !== 'disposed') this.state = 'waiting'
      }
      if (isThenable(cleanup)) return cleanup.then(after)
      after()
    }

    const afterWithdraw = () => {
      if (wasLoading && run) return run.then(finish)
      return finish()
    }

    const withdrawn = this.#withdrawServices()
    if (isThenable(withdrawn)) return withdrawn.then(afterWithdraw)
    return afterWithdraw()
  }

  dispose(): void | Promise<void> {
    if (this.state === 'disposed') return
    const wasLoading = this.state === 'loading'
    const run = this.#run
    this.state = 'disposed'
    this.#activation += 1
    this.#stale = true

    const finish = () => {
      this.#run = null
      const cleanup = this.#teardown()
      const after = () => {
        this.committed.clear()
        this.runtime.fibers.delete(this)
        if (this.parent) {
          const index = this.parent.children.indexOf(this)
          if (index >= 0) this.parent.children.splice(index, 1)
        }
      }
      if (isThenable(cleanup)) return cleanup.then(after)
      after()
    }

    const afterWithdraw = () => {
      if (wasLoading && run) return run.then(finish)
      return finish()
    }

    const withdrawn = this.#withdrawServices()
    if (isThenable(withdrawn)) return withdrawn.then(afterWithdraw)
    return afterWithdraw()
  }
}

export class Context {
  readonly id: number
  readonly runtime: Runtime
  readonly fiber: Fiber

  constructor(runtime?: Runtime, fiber?: Fiber) {
    this.runtime = runtime ?? new Runtime()
    this.fiber = fiber ?? new Fiber(this.runtime, null, null, [], 'root')
    this.id = this.fiber.id
  }

  get state(): FiberState {
    return this.fiber.state
  }

  get disposed(): boolean {
    return this.fiber.state === 'disposed'
  }

  effect(execute: () => EffectResult, label?: string): Disposer {
    return this.fiber.effect(execute, label)
  }

  provide(key: string, value: unknown): Disposer {
    return this.fiber.provide(key, value)
  }

  get(key: string): unknown {
    return this.fiber.get(key)
  }

  plugin(plugin: Plugin): Context {
    return this.fiber.spawn(plugin)
  }

  inject(deps: readonly string[], callback: (ctx: Context) => EffectResult): Context {
    return this.plugin({ inject: deps, apply: callback })
  }

  dispose(): void | Promise<void> {
    return this.fiber.dispose()
  }

  settle(): Promise<void> {
    return this.runtime.settle()
  }
}

export function install(...plugins: Plugin[]): Context {
  const root = new Context()
  for (const plugin of plugins) root.plugin(plugin)
  return root
}
```
