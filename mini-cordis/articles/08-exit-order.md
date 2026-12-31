# mini-cordis（八）：consumer 的退出顺序

上一章让 consumer 在 provider 变化时停用并重新激活，却没有规定 provider 和 consumer 谁先清理。如果 provider 先清理，比如 `A:down` 关闭了数据库连接，而 consumer 的清理还要读写这个连接，就会访问一个已经关闭的资源。

清理顺序因此需要保证，**依赖某个 service 的 fiber 全部清理完之后，提供它的 fiber 才开始清理自己。** 第 7 章第一个测试的日志正好暴露了这个问题，`A:down` 排在 `consumer:A:down` 和 `unregister:A` 前面。

## 清理期间使用 service

假设有四个 plugin，DB 提供 `db`；C1 依赖 `db` 和 `api`；C2 依赖 `db`；C3 依赖 `api`。

C1 的清理函数需要调用 `db` 做最后的收尾，C3 的清理函数也需要调用 `api`。现在要卸载 DB。

DB 先关闭数据库连接，C1 的清理函数就访问不到 `db`；C1 先收走 `api`，C3 的清理函数就访问不到 `api`。退出顺序因此受依赖关系约束，依赖 DB 的 C1、C2 要先于 DB 完成清理，依赖 C1 的 C3 要先于 C1 完成清理，C1 和 C2 之间没有规定的先后。

依赖关系（箭头从使用方指向提供方）：

```text
C3 ---- uses api ----> C1 ---- uses db ----> DB
                       C2 ---- uses db ----> DB
```

卸载 DB 时的清理顺序（箭头表示先于）：

```text
C3 ---> C1 ----->+------+
                 |  DB  |
C2 ------------->+------+
```

C1 和 C2 之间没有规定的先后。

## 先撤 service，再清理自己

只靠讨论过的逆序清理做不到这一点，第 7 章的日志就是例子。DB 的 `provide` effect 往往注册得早，逆序撤销时排在后面；DB 之后注册的 effect（比如关闭数据库连接）先执行，那时 C1 还没收到任何通知。

所以 fiber 在开始停用或卸载时，先把自己提供的全部 service 从环境里撤销，并通知依赖它们的 fiber：

``` {.ts #fiber/withdraw}
// export class Fiber {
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
// }
```

先删掉全部记录，再逐个通知，是为了让收到通知的 fiber 看到的环境已经完整地反映了这次 withdraw。之后 `provide` effect 的 disposer 再调用 `removeService()` 时，记录已经不在了，什么也不用做。

停用（`deactivate` -> `waiting`）和卸载（`dispose` -> `disposed`）走同一条路径 `#shutdown()`，只是终态不同：

``` {.ts #fiber/exit .redefine}
// export class Fiber {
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
// }
```

``` {.ts #fiber/shutdown}
// export class Fiber {
  #shutdown(next: 'waiting' | 'disposed'): void | Promise<void> {
    if (next === 'disposed') this.state = 'disposed';
    return andThen(this.#withdrawServices(), () => this.#release(next));
  }
// }
```

`#shutdown()` 分两步：

1. `#withdrawServices()` 撤销 service，等所有受影响的 fiber 完成停用；
2. `#release()` 逆序清理自己的 effect，无论成功与否都清空 `committed`，再按终点把 fiber 从树上移除或放回 `waiting`。停用期间如果有人调用了 `dispose()`，状态已经是 `disposed`，就不再改回 `waiting`。

异步的停用需要过一段时间才完成，这期间 fiber 仍处在 `active` 或 `loading`，可能再次被要求停用或卸载。这样两个入口都用第 2 章的 `#trackClosing()` 把进行中的退出记在 `#closing` 上：

- 退出进行中再次 `deactivate()`，直接返回同一个 Promise，不会把清理再启动一遍。第 3 章的异步失败回滚也注册在 `#closing` 上，所以回滚期间收到依赖变化的通知，同样不会再清理一遍；
- 停用期间 `dispose()`，状态立即变成 `disposed`，等这次停用结束后再 `#release('disposed')`，把 fiber 从树上移除；
- 卸载期间再次 `dispose()`，返回进行中的那次卸载，调用方 `await` 它就能等到清理真正结束。

```text
normal:
  active --deactivate()--> [ closing ] --release('waiting')--> waiting

during closing:
  deactivate() again -----> return the same Promise
  dispose() --------------> state = disposed
                            [ closing ] --release('disposed')--> disposed (detached)
  dispose() again ---------> return the same Promise
```

回到开头的例子，卸载 DB 时，`db` 先从环境里消失，C1、C2 收到通知并开始停用。C1 停用时同样先撤走 `api`，C3 收到通知并完成清理；随后 C1、C2 完成清理，DB 最后才执行自己的 disposer。每一层都等下游清理完再动手，依赖链再长也一样。

```text
DB.dispose()
  |
  |  withdraw db --> notify C1, C2
  |                    |
  |                    |  C1: withdraw api --> notify C3
  |                    |                         |
  |                    |                         +--> C3 cleanup done
  |                    |
  |                    +--> C1 cleanup done
  |                    +--> C2 cleanup done
  |
  v
DB runs its own disposer
```

## 清理期间使用旧的 service

service 在退出开始时就已经从环境里删掉，但 consumer 的 disposer 仍可能需要用它原来的实例。`ctx.get()` 会优先读 `committed`（第 6 章），而 `committed` 要等 `#release()` 清理完才清空，所以 C1 在清理中调用 `ctx.get('db')` 仍能拿到原来的 `db`。退出顺序还保证 DB 此时尚未执行自己的 disposer，拿到的这个 `db` 仍然可用；至于新装的 plugin，只能看到环境当前的值，也就是说，对于新装的 plugin，`db` 已经不存在了。这样，正在退出的 plugin 可以用旧实例完成收尾，新 plugin 看不到已经退出的 service。

## 完整的 `src/08-exit-order.ts`

把改写后的退出路径和新增的 `#withdrawServices()`、`#shutdown()` 合进 runtime，得到 `src/08-exit-order.ts`；完整代码见附录“完整源码”。

``` {.ts #fiber/members .append}
<<fiber/withdraw>>

<<fiber/shutdown>>
```

``` {.ts file=src/08-exit-order.ts}
<<module>>
```

## 测试

```sh
node --test test/08-exit-order.test.ts
```


## 练习

1. 在 C1 的清理函数里调用 `ctx.get('api')`（C1 提供 `api`，但没有声明依赖它），观察拿到的是什么，并解释为什么和同一处的 `ctx.get('db')` 不同。
2. 删掉 `#shutdown()` 里的 `#withdrawServices()`，只靠 `provide` effect 的 disposer 撤走 service，运行第一个测试，看哪几条断言失败。再把 DB 里的 `ctx.provide('db', db)` 挪到 `DB:down` 那个 effect 之后注册，说明为什么这样 DB 这一层又能通过，以及为什么不能要求 plugin 作者都这样写。
