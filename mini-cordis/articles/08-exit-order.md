# mini-cordis（八）：使用者的退出顺序

第 7 章里，provider A 退出时 consumer 先停用再重新等依赖。本章看清理顺序中更具体的一条约束：**使用者完成清理后，提供者再关闭自己的资源**。

## 清理阶段的服务使用

假设有三个插件：P 提供 `db`；C1 依赖 `db` 并提供 `api`；C2 依赖 `db`；C3 依赖 `api`。

C1 的清理函数需要调用 `db` 做最后的收尾，C3 的清理函数也需要调用 `api`。现在要卸载 P。

P 先关闭数据库连接，C1 的清理函数就访问不到 `db`；C1 先收走 `api`，C3 的清理函数就访问不到 `api`。退出顺序因此受依赖关系约束：依赖 P 的 C1、C2 要先于 P 完成清理，依赖 C1 的 C3 要先于 C1 完成清理，C1 和 C2 之间没有规定的先后。

## 服务撤走与依赖清理

mini-cordis 的 fiber 在开始停用或卸载时，先把自己的 service 从环境里撤走：

``` {.ts #fiber/withdraw}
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
```

`deactivate()` 和 `dispose()` 都先调用 `#withdrawServices()`，等它返回的通知链完成，再运行自己的清理。退出从 P 开始：`db` 从环境里消失，依赖 `db` 的 C1、C2 收到通知并进入停用。C1 停用时先撤走 `api`，C3 收到通知并完成清理；随后 C1 完成清理，C2 完成清理，P 最后执行自己的 disposer。代码里带 `wasLoading`、`#run`、`#activation`、`#stale` 的分支用于异步加载过期的情况，第 10 章会解释；这里先看同步退出部分。两个退出入口共用下方这套结构：

``` {.ts #fiber/deactivate-dispose}
  deactivate(): void | Promise<void> {
    if (this.state === 'disposed' || this.state === 'waiting') return
    const wasLoading = this.state === 'loading'
    const run = this.#run
    this.#activation += 1
    this.#stale = true

    const finish = () => {
      this.#run = null
      const after = () => {
        this.committed.clear()
        if (this.state !== 'disposed') this.state = 'waiting'
      }
      let cleanup: void | Promise<void>
      try {
        cleanup = this.#teardown()
      } catch (error) {
        after()
        throw error
      }
      if (isThenable(cleanup)) {
        return cleanup.then(
          () => after(),
          (error) => {
            after()
            throw error
          },
        )
      }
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
      const after = () => {
        this.committed.clear()
        this.runtime.fibers.delete(this)
        if (this.parent) {
          const index = this.parent.children.indexOf(this)
          if (index >= 0) this.parent.children.splice(index, 1)
        }
      }
      let cleanup: void | Promise<void>
      try {
        cleanup = this.#teardown()
      } catch (error) {
        after()
        throw error
      }
      if (isThenable(cleanup)) {
        return cleanup.then(
          () => after(),
          (error) => {
            after()
            throw error
          },
        )
      }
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
```

`test/08-exit-order.test.ts` 用日志记录这个过程，检查 `C3` 在 `C1` 之前清理、`C1` 和 `C2` 在 `P` 之前清理。

## 清理期间的旧服务视图

C1 的清理函数调用 `ctx.get('db')`，C3 的清理函数调用 `ctx.get('api')`。此时环境里的 service 已经被撤掉了，但它们的 `committed` 视图里还保留着激活时的实例：

``` {.ts #fiber/get}
  get(key: string): unknown {
    const committed = this.committed.get(key)
    if (committed) return committed.value
    return this.runtime.services.get(key)?.value
  }
```

`committed` 要等整个 `#teardown()` 结束才清空。因此使用者在清理时仍能访问它原来依赖的那份 service；新插件只能看到环境当前的值。

## 测试

``` {.ts file=test/08-exit-order.test.ts}
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { Context, install } from '../src/runtime.ts'

test('撤销 provider 时先停完 consumer，再执行 provider 的清理', async () => {
  const log: string[] = []
  const api = { name: 'api' }
  const app = install()

  const provider = app.plugin((ctx) => {
    log.push('P:up')
    ctx.provide('db', { name: 'db' })
    ctx.effect(() => () => log.push('P:down'))
  })

  const c1 = app.plugin({
    inject: ['db'],
    apply(ctx) {
      log.push('C1:up')
      ctx.provide('api', api)
      ctx.effect(() => () => {
        log.push('C1:down')
        assert.equal(ctx.get('db') !== undefined, true)
      })
    },
  })

  const c2 = app.plugin({
    inject: ['db'],
    apply(ctx) {
      log.push('C2:up')
      ctx.effect(() => () => log.push('C2:down'))
    },
  })

  const c3 = app.plugin({
    inject: ['api'],
    apply(ctx) {
      log.push('C3:up')
      ctx.effect(() => () => {
        log.push('C3:down')
        assert.equal(ctx.get('api'), api)
      })
    },
  })

  await app.settle()
  assert.deepEqual(log, ['P:up', 'C1:up', 'C2:up', 'C3:up'])

  await provider.dispose()
  await app.settle()

  const index = (event: string) => log.indexOf(event)
  assert.equal(index('C3:down') < index('C1:down'), true)
  assert.equal(index('C1:down') < index('P:down'), true)
  assert.equal(index('C2:down') < index('P:down'), true)
  assert.equal(c1.state, 'waiting')
  assert.equal(c2.state, 'waiting')
  assert.equal(c3.state, 'waiting')

  await app.dispose()
})
```

## 练习

1. 把 C1 改成在清理函数里调用 `ctx.get('api')`，观察 `committed` 里的值。
2. 删除 `#withdrawServices()` 的提前调用，只依赖 `provide` effect 的 disposer，看看退出顺序会怎样变化。
