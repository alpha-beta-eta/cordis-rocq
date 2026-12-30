# mini-cordis（八）：consumer 的退出顺序

第 7 章第一个测试的日志里，`A:down` 排在 `consumer:A:down` 和 `unregister:A` 之前：provider A 先执行了自己的清理，consumer 才收到通知开始清理。如果 `A:down` 关闭的是数据库连接，consumer 的清理就会访问一个已经关闭的资源。本章要保证：**依赖某个 service 的 fiber 全部清理完之后，提供它的 fiber 才开始清理自己。**

## 清理期间使用 service

假设有四个插件：P 提供 `db`；C1 依赖 `db` 并提供 `api`；C2 依赖 `db`；C3 依赖 `api`。

C1 的清理函数需要调用 `db` 做最后的收尾，C3 的清理函数也需要调用 `api`。现在要卸载 P。

P 先关闭数据库连接，C1 的清理函数就访问不到 `db`；C1 先收走 `api`，C3 的清理函数就访问不到 `api`。退出顺序因此受依赖关系约束：依赖 P 的 C1、C2 要先于 P 完成清理，依赖 C1 的 C3 要先于 C1 完成清理，C1 和 C2 之间没有规定的先后。

## 先撤 service，再清理自己

只靠第 2 章的逆序清理做不到这一点，第 7 章的日志就是例子：P 的 `provide` effect 往往登记得早，逆序撤销时排在后面；P 之后登记的 effect（比如关闭数据库连接）先执行，那时 C1 还没收到任何通知。

所以 fiber 在开始停用或卸载时，先把自己提供的全部 service 从环境里撤走，并通知依赖它们的 fiber：

``` {.ts #fiber/withdraw}
  #withdrawServices(): void | Promise<void> {
    const records = [...this.runtime.services.values()].filter((record) => record.owner === this);
    for (const record of records) this.runtime.services.delete(record.key);
    let task: Promise<void> | undefined;
    for (const record of records) {
      const result = this.runtime.notify(record.key);
      if (isThenable(result)) task = task ? task.then(() => result) : result;
    }
    return task;
  }
```

先删掉全部记录、再逐个通知，是为了让收到通知的 fiber 看到的环境已经完整地反映了这次退出。之后 `provide` effect 的 disposer 再调用 `removeService()` 时，记录已经不在，什么也不做。

停用（`deactivate`，回到 `waiting`）和卸载（`dispose`，进入 `disposed`）走同一条路径 `#shutdown()`，只是终点不同：

``` {.ts #fiber/exit .redefine}
  deactivate(): void | Promise<void> {
    if (this.state === 'disposed' || this.state === 'waiting') return;
    if (this.#closing) return this.#closing;
    return this.#trackClosing(this.#shutdown('waiting'));
  }

  dispose(): void | Promise<void> {
    if (this.state === 'disposed') return this.#closing ?? undefined;
    const closing = this.#closing;
    if (closing) {
      this.state = 'disposed';
      const release = () => this.#release('disposed');
      return this.#trackClosing(closing.then(release, release));
    }
    return this.#trackClosing(this.#shutdown('disposed'));
  }

  #release(next: 'waiting' | 'disposed'): void | Promise<void> {
    return andFinally(
      () => this.#teardown(),
      () => {
        this.committed.clear();
        if (next === 'disposed') this.#detach();
        else if (this.state !== 'disposed') this.state = 'waiting';
      },
    );
  }
```

``` {.ts #fiber/shutdown}
  #shutdown(next: 'waiting' | 'disposed'): void | Promise<void> {
    if (next === 'disposed') this.state = 'disposed';
    return andThen(this.#withdrawServices(), () => this.#release(next));
  }
```

`#shutdown()` 分两步：

1. `#withdrawServices()` 撤走 service，等所有受影响的 fiber 完成停用；
2. `#release()` 逆序清理自己的 effect，无论成败都清空 `committed`，再按终点把 fiber 摘下或放回 `waiting`。停用期间如果有人调用了 `dispose()`，状态已经是 `disposed`，就不再改回 `waiting`。

异步的停用需要过一段时间才完成，这期间 fiber 仍处在 `active` 或 `loading`，可能再次被要求停用或卸载。两个入口都用第 2 章的 `#trackClosing()` 把进行中的退出记在 `#closing` 上：

- 退出进行中再次 `deactivate()`：直接返回同一个 Promise，不会把清理再启动一遍。第 3 章的异步失败回滚也登记在 `#closing` 上，所以回滚期间收到依赖变化的通知，同样不会再清理一遍；
- 停用期间 `dispose()`：状态立即变成 `disposed`，等这次停用结束后再 `#release('disposed')`，把 fiber 从树上摘下；
- 卸载期间再次 `dispose()`：返回进行中的那次卸载，调用方 `await` 它就能等到清理真正结束。

回到开头的例子：卸载 P 时，`db` 先从环境里消失，C1、C2 收到通知并开始停用。C1 停用时同样先撤走 `api`，C3 收到通知并完成清理；随后 C1、C2 完成清理，P 最后才执行自己的 disposer。每一层都等下游清理完再动手，依赖链再长也一样。

第 10 章会给 `#shutdown()` 加上异步加载被打断时的处理，`#release()` 和这里的两个入口保持不变。

## 清理期间的旧 service 视图

C1 的清理函数调用 `ctx.get('db')` 时，`db` 已经从环境里撤掉了，但 `get()` 优先读 `committed`（第 6 章），而 `committed` 要等 `#release()` 清理完才清空，所以 C1 仍能拿到原来的 `db`，第 7 章练习 1 已经观察过这一点。本章新增的保证是：这时 P 还没执行自己的 disposer，拿到的 `db` 仍然可用。新装的插件只能看到环境当前的值。

## 完整的 `src/08-exit-order.ts`

把改写后的退出路径和新增的 `#withdrawServices()`、`#shutdown()` 合进运行时，得到 `src/08-exit-order.ts`：

``` {.ts #fiber/members .append}
<<fiber/withdraw>>

<<fiber/shutdown>>
```

``` {.ts file=src/08-exit-order.ts}
<<module>>
```

## 测试

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/08-exit-order.test.ts'
```

``` {.ts file=test/08-exit-order.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install } from '../src/08-exit-order.ts';

test('撤销 provider 时先停完 consumer，再执行 provider 的清理', async () => {
  const log: string[] = [];
  const db = { name: 'db' };
  const api = { name: 'api' };
  const app = install();

  const provider = app.plugin((ctx) => {
    log.push('P:up');
    ctx.provide('db', db);
    ctx.effect(() => () => {
      log.push('P:down');
    });
  });

  const c1 = app.plugin({
    inject: ['db'],
    apply(ctx) {
      log.push('C1:up');
      ctx.provide('api', api);
      ctx.effect(() => () => {
        log.push('C1:down');
        assert.equal(ctx.get('db'), db);
      });
    },
  });

  const c2 = app.plugin({
    inject: ['db'],
    apply(ctx) {
      log.push('C2:up');
      ctx.effect(() => () => {
        log.push('C2:down');
      });
    },
  });

  const c3 = app.plugin({
    inject: ['api'],
    apply(ctx) {
      log.push('C3:up');
      ctx.effect(() => () => {
        log.push('C3:down');
        assert.equal(ctx.get('api'), api);
      });
    },
  });

  await app.settle();
  assert.deepEqual(log, ['P:up', 'C1:up', 'C2:up', 'C3:up']);

  await provider.dispose();
  await app.settle();

  const index = (event: string) => log.indexOf(event);
  assert.equal(index('C3:down') < index('C1:down'), true);
  assert.equal(index('C1:down') < index('P:down'), true);
  assert.equal(index('C2:down') < index('P:down'), true);
  assert.equal(c1.state, 'waiting');
  assert.equal(c2.state, 'waiting');
  assert.equal(c3.state, 'waiting');
  assert.deepEqual(app.runtime.errors, []);

  await app.dispose();
});

test('provider 的 disposer 是异步的，也要等 consumer 的异步清理完成后才执行', async () => {
  const log: string[] = [];
  const tick = () => new Promise<void>((resolve) => setTimeout(resolve, 1));
  const app = install();

  const provider = app.plugin((ctx) => {
    ctx.provide('db', {});
    ctx.effect(() => async () => {
      await tick();
      log.push('P:closed');
    });
  });
  app.plugin({
    inject: ['db'],
    apply(ctx) {
      ctx.effect(() => async () => {
        await tick();
        log.push('C:flushed');
      });
    },
  });
  await app.settle();

  await provider.dispose();
  assert.deepEqual(log, ['C:flushed', 'P:closed']);
  await app.dispose();
});
```

## 练习

1. 在 C1 的清理函数里调用 `ctx.get('api')`（C1 提供 `api`，但没有声明依赖它），观察拿到的是什么，并解释为什么和同一处的 `ctx.get('db')` 不同。
2. 删掉 `#shutdown()` 里的 `#withdrawServices()`，只靠 `provide` effect 的 disposer 撤走 service，运行本章第一个测试，看哪几条断言失败。再把 P 里的 `ctx.provide('db', db)` 挪到 `P:down` 那个 effect 之后登记，说明为什么这样 P 这一层又能通过，以及为什么不能要求插件作者都这样写。
