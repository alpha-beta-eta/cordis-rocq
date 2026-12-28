# mini-cordis（五）：独立撤销

前四章的插件只修改自己的状态，或者只往表里加自己的记录。本章看两个插件修改同一个共享对象时会发生什么。

## 写回旧值的撤销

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

每个插件都返回了撤销操作，每个撤销操作单独看也正确。问题在于撤销记录里保存的是修改前的**快照**。撤销 A 时，它把整个格子写回了旧值，连 B 做的修改一起抹掉了。

## 撤销的作用范围

前面几章的 `ToolRegistry` 没有这个问题。A 登记 `run_tests`，B 登记 `list_files`，每个 tool 用名字标识自己。A 的撤销操作删除 `run_tests`，根本碰不到 B 的 `list_files`。

所以共享对象设计者可以选择：给每份登记一个身份，撤销时按身份删除；或者规定同一项只能由一个插件登记，撞名时后来的插件失败并回滚；或者不直接改共享值，让插件提交一份登记，当前值从所有仍有效的登记计算出来。

`ToolRegistry.register()` 用的是第一种方案：tool 名是身份，重名抛错。`test/05-independence.test.ts` 第一个测试验证两个插件登记不同 tool 时各撤各的。

`scenarios/settings.ts` 把提示符改成第三种：

``` {.ts file=scenarios/settings.ts}
import type { Disposer } from '../src/effects.ts'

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
      this.#entries = this.#entries.filter((item) => item !== entry)
    }
  }
}
```

插件 A、B 各登记一个值。当前值取最后一条登记：A 卸掉后只剩 B 的 `# `，B 卸掉后回到默认值 `$ `。每个插件的撤销操作只删自己的登记项。

## 冲突与整体回滚

如果 B 的插件先登记了 `list_files`，再登记已经存在的 `run_tests`，第二次登记抛错。因为还在加载阶段，第 3 章的失败回滚会撤销 B 已经做的 `list_files` 登记，A 的 `run_tests` 留下。

运行时调用插件提交的 disposer。接口设计者和插件作者遵守同一条约定：撤销操作只碰自己 effect 留下的东西；绕过登记接口直接修改别人对象字段的改动由插件作者负责。

## 第二阶段的组装

第 2–5 章完成了第二阶段。下面的根块把第 2、3 章的片段按顺序拼成 `src/effects.ts`；根块展开时使用的是它之前出现的各片段定义：

``` {.ts file=src/effects.ts}
<<types/effect>>

<<types/plugin>>

<<runtime/helpers>>

export class Runtime {
<<runtime/members>>
}

export class Fiber {
<<fiber/fields>>

<<fiber/constructor>>

<<fiber/assert-effect>>

<<fiber/effect>>

<<fiber/teardown>>

<<fiber/spawn>>

<<fiber/adopt>>

<<fiber/fill-record>>

<<fiber/fail-sync>>

<<fiber/schedule>>

<<fiber/exit>>

<<fiber/closing>>
}

export class Context {
<<context/members>>
}

<<runtime/install>>
```

## 测试

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/05-independence.test.ts'
```

``` {.ts file=test/05-independence.test.ts}
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install, type Context } from '../src/effects.ts'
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

test('写回旧值的撤销会覆盖后面的修改；按登记撤销不会', async () => {
  let current = '$ '
  const naive = (value: string) => (ctx: Context) => {
    ctx.effect(() => {
      const previous = current
      current = value
      return () => {
        current = previous
      }
    })
  }

  const setting = new Setting<string>('$ ')
  const entry = (value: string) => (ctx: Context) => {
    ctx.effect(() => setting.register(value))
  }

  const naiveApp = install()
  const naiveA = naiveApp.plugin(naive('λ> '))
  naiveApp.plugin(naive('# '))
  assert.equal(current, '# ')
  await naiveA.dispose()
  assert.equal(current, '$ ')
  await naiveApp.dispose()
  assert.equal(current, 'λ> ')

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

## 练习

1. 给 `Setting` 增加一个 `replace` 操作，让它和 `register` 产生的撤销操作能够共存，同时保持卸载顺序无关。
2. 先给 `ToolRegistry` 增加一个返回内部 `#tools` 的调试方法，再写一个插件绕过 `register()` 直接对它 `set`/`delete`。观察卸载后残留状态，并说明为什么 `register()` 的 disposer 接管不了这种改动。
