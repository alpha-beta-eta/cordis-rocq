# mini-cordis（五）：各撤各的

前四篇的插件只改自己的状态，或者只往表里加自己的记录。这一篇看两个插件修改同一个共享对象时会发生什么。

## 写回旧值的逆

假设有一个提示符，初值是 `$ `。插件只拿到一个“设为某个值”的接口，于是它这样写 disposer：

```ts
let current = '$ '

const setPrompt = (value: string) => (ctx: Context) => {
  ctx.effect(() => {
    const previous = current
    current = value
    return () => {
      current = previous
    }
  })
}
```

插件 A 设成 `λ> `，插件 B 再设成 `# `。现在卸掉 A：A 的 disposer 把 `previous`（也就是 `$ `）写回去，B 设的 `# ` 被冲掉了。此时 B 还处于活跃状态，它以为自己设置的值还在。

再卸掉 B：B 把它的 `previous`（`λ> `）写回去。A 早就卸掉了，它的值却回来了。

每个插件都交出了逆，每个逆单独看也正确。问题在于逆里保存的是修改前的**快照**。撤销 A 时，它把整个格子写回了旧值，连 B 做的修改一起抹掉了。

## 逆只碰自己留下的东西

两篇之前的 `ToolRegistry` 没有这个问题。A 登记 `run_tests`，B 登记 `list_files`，每个 tool 用名字标识自己。A 的逆删除 `run_tests`，根本碰不到 B 的 `list_files`。

所以服务设计者可以选的做法有三种：

1. 给每份登记一个身份，逆按身份删除；
2. 同一项只能有一个主人，撞名时后来的插件失败并回滚；
3. 不直接改共享值，让插件交一份登记，当前值从所有仍有效的登记推出来。

`ToolRegistry.register()` 用的是第 1 种：tool 名是身份，重名抛错。`test/05-independence.test.ts` 第一个测试验证两个插件登记不同 tool 时各撤各的。

`scenarios/settings.ts` 把提示符改成第 3 种：

```ts
export class Setting<T> {
  #default: T
  #entries: Array<{ id: number; value: T }> = []
  #nextId = 1

  constructor(defaultValue: T) {
    this.#default = defaultValue
  }

  get(): T {
    const last = this.#entries[this.#entries.length - 1]
    return last ? last.value : this.#default
  }

  register(value: T): Disposer {
    const entry = { id: this.#nextId++, value }
    this.#entries.push(entry)
    return () => {
      const index = this.#entries.indexOf(entry)
      if (index >= 0) this.#entries.splice(index, 1)
    }
  }
}
```

插件 A、B 各登记一个值。当前值取最后一条登记：A 卸掉后只剩 B 的 `# `，B 卸掉后回到默认值 `$ `。每个插件的逆只删自己的登记项。

## 冲突时整体回滚

如果 B 的插件先登记了 `list_files`，再登记已经存在的 `run_tests`，第二次登记抛错。因为还在加载阶段，第 3 章的失败回滚会撤销 B 已经做的 `list_files` 登记。A 的 `run_tests` 留下。第三个测试检查的就是这一点。

## 和真实 Cordis 对照

真实 Cordis 的 `ctx.provide()` 在 `vendor/cordis/src/reflect.ts` 里检查同名 service：已经被别的 fiber 提供时直接抛错，第二个插件加载失败并回滚。`ctx.on()` 每次监听都新建一条记录，注销时删除的是这一条记录，而不是按处理函数名字删除。

但要注意：运行时不知道你写的 disposer 到底碰了什么。`ctx.effect` 只能保证调用你交出的函数。如果插件绕过服务的登记接口，直接修改别人对象上的字段，runtime 照样帮不上忙。服务设计者和插件作者要遵守这条约定：逆只碰自己效应留下的东西。

## 练习

1. 给 `Setting` 增加一个 `replace` 操作，让它和 `register` 产生的逆能够共存，同时保持卸载顺序无关。
2. 在 `ToolRegistry` 里记录每个 tool 的注册者 id，逆按注册者删除而不是按名字删除。分析这样能不能处理重名。
3. 写一个插件，绕过 `ToolRegistry.register()` 直接调用内部 `Map` 修改工具表。观察卸载后残留状态。

---

## 附：本章示例与测试源码

下面是本章用到的示例模块与测试源码，tangle 后分别写入 `scenarios/` 和 `test/`。

<!-- tangle: scenarios/settings.ts -->
```ts
import type { Disposer } from '../src/runtime.ts'

export class Setting<T> {
  #default: T
  #entries: Array<{ id: number; value: T }> = []
  #nextId = 1

  constructor(defaultValue: T) {
    this.#default = defaultValue
  }

  get(): T {
    const last = this.#entries[this.#entries.length - 1]
    return last ? last.value : this.#default
  }

  register(value: T): Disposer {
    const entry = { id: this.#nextId++, value }
    this.#entries.push(entry)
    return () => {
      const index = this.#entries.indexOf(entry)
      if (index >= 0) this.#entries.splice(index, 1)
    }
  }
}
```

<!-- tangle: test/05-independence.test.ts -->
```ts
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install } from '../src/runtime.ts'
import { Setting } from '../scenarios/settings.ts'
import type { Tool } from '../scenarios/tools.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

test('两个插件在同一张表里各登记各的 tool，卸载互不影响', async () => {
  const tools = new ToolRegistry()
  const listFilesTool: Tool = { name: 'list_files', description: '列出文件' }
  const app = install()

  const a = app.plugin((ctx) => {
    ctx.effect(() => tools.register(runTestsTool))
  })
  const b = app.plugin((ctx) => {
    ctx.effect(() => tools.register(listFilesTool))
  })

  assert.deepEqual(tools.names(), ['list_files', 'run_tests'])
  await a.dispose()
  assert.deepEqual(tools.names(), ['list_files'])
  await b.dispose()
  assert.deepEqual(tools.names(), [])
  await app.dispose()
})

test('写回旧值的逆会冲掉后面的修改；按登记撤销不会', async () => {
  let current = '$ '
  const naive = (value: string) => (ctx: import('../src/runtime.ts').Context) => {
    ctx.effect(() => {
      const previous = current
      current = value
      return () => {
        current = previous
      }
    })
  }

  const setting = new Setting<string>('$ ')
  const entry = (value: string) => (ctx: import('../src/runtime.ts').Context) => {
    ctx.effect(() => setting.register(value))
  }

  const naiveApp = install()
  const naiveA = naiveApp.plugin(naive('λ> '))
  naiveApp.plugin(naive('# '))
  await naiveA.dispose()
  assert.equal(current, '$ ')
  await naiveApp.dispose()

  const entryApp = install()
  const entryA = entryApp.plugin(entry('λ> '))
  entryApp.plugin(entry('# '))
  await entryA.dispose()
  assert.equal(setting.get(), '# ')
  await entryApp.dispose()
  assert.equal(setting.get(), '$ ')
})

test('撞名 tool 的插件整体回滚，先登记的插件不受影响', () => {
  const tools = new ToolRegistry()
  const app = install((ctx) => {
    ctx.effect(() => tools.register(runTestsTool))
  })

  assert.throws(
    () =>
      app.plugin((ctx) => {
        ctx.effect(() => tools.register({ name: 'list_files', description: '列出文件' }))
        ctx.effect(() => tools.register(runTestsTool))
      }),
    /already registered/,
  )
  assert.deepEqual(tools.names(), ['run_tests'])
})
```
