# mini-cordis（八）：先停使用者

第七篇里，provider A 退出时 consumer 先停用再重新等依赖。这一篇看清理顺序中更具体的一条约束：**使用者清理完之前，提供者不能先把自己的东西关掉**。

## 清理时还要用服务

假设有三个插件：

- P 提供 `db`；
- C1 依赖 `db`，并提供 `api`；
- C2 依赖 `db`；
- C3 依赖 `api`。

C1 的清理函数需要调用 `db` 做最后的收尾，C3 的清理函数也需要调用 `api`。现在要卸载 P。

如果 P 先关闭数据库连接，C1 清理时就无法访问 `db`。如果 C1 先把自己提供的 `api` 收掉，C3 清理时就无法访问 `api`。所以退出顺序受依赖关系约束：

- 依赖 P 的 C1、C2 要先于 P 完成清理；
- 依赖 C1 的 C3 要先于 C1 完成清理；
- C1 和 C2 之间没有规定的先后。

## 先收走服务，再按依赖撤

mini-cordis 的 fiber 在开始停用或卸载时，先把自己的 service 从环境里撤走：

```ts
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

`deactivate()` 和 `dispose()` 都先调用 `#withdrawServices()`，等它返回的通知链完成，再运行自己的清理。这样：

1. P 开始退出，`db` 从环境里消失；
2. 依赖 `db` 的 C1、C2 收到通知，进入停用；
3. C1 停用时先撤走 `api`，C3 收到通知并完成清理；
4. 然后 C1 完成清理，C2 完成清理；
5. P 最后执行自己的 disposer。

`test/08-exit-order.test.ts` 用日志记录这个过程，检查 `C3` 在 `C1` 之前清理、`C1` 和 `C2` 在 `P` 之前清理。

## 清理期间还能读到旧服务

第 3、4 步里，C1 的清理函数调用 `ctx.get('db')`，C3 的清理函数调用 `ctx.get('api')`。此时环境里的 service 已经被撤掉了，但它们的 `committed` 视图里还保留着激活时的实例：

```ts
get(key: string): unknown {
  const committed = this.committed.get(key)
  if (committed) return committed.value
  return this.runtime.services.get(key)?.value
}
```

`committed` 要等整个 `#teardown()` 结束才清空。所以使用者在清理时还能访问它原来依赖的那份 service，而新的插件已经不能从环境里取得它。

## 和真实 Cordis 对照

`vendor/cordis/src/reflect.ts` 的 `provide()` disposer 在删除 binding 后，会等待所有 direct dependents 的清理完成才结束。draft 第 245 行附近把退出顺序写成五个阶段，并说明 C2 与 C1、C3 之间没有额外顺序约束。mini-cordis 的 `#withdrawServices()` 更早地把 service 收走，顺序意图相同，代价是实现做了简化：同一 fiber 的多个 service 一起先撤，而且没有实现复杂的隔离作用域。

## 练习

1. 在测试里再加一个依赖 `api` 的插件，验证它也先于 C1 清理。
2. 把 C1 改成在清理函数里调用 `ctx.get('api')`，观察 `committed` 里的值。
3. 删除 `#withdrawServices()` 的提前调用，只依赖 `provide` effect 的 disposer，看看退出顺序会怎样变化。

---

## 附：本章测试源码

下面是本章生成到 `test/` 的完整测试源码。

<!-- tangle: test/08-exit-order.test.ts -->
```ts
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
  assert.equal(index('C3:down') < index('C2:down'), true)
  assert.equal(c1.state, 'waiting')
  assert.equal(c2.state, 'waiting')
  assert.equal(c3.state, 'waiting')

  await app.dispose()
})
```
