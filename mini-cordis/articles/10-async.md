# mini-cordis（十）：异步加载

到目前为止，plugin 在 `apply` 里同步完成所有工作，但真实 plugin 经常要等待，需要连接服务器、读取文件或发起网络请求。要让 plugin 能等待，`apply` 就要能返回 Promise；runtime 也要处理加载中途的变化，plugin 可能还没加载完，依赖它的 provider 就走了。本系列前面的章节已经涉及异步清理，只是还没有让 plugin 异步加载。

## 异步 plugin

`apply` 可以是异步函数：

```ts
const slow = {
  inject: ['tools'],
  async apply(ctx: Context) {
    await delay(10);
    const registry = ctx.get('tools') as ToolRegistry;
    ctx.effect(() => registry.register(runTestsTool));
  },
};
```

`app.plugin(slow)` 返回时，plugin 还没有装完：

```ts
const slowCtx = app.plugin(slow);
slowCtx.state; // 'loading'
await app.settle();
slowCtx.state; // 'active'
```

类型上，`PluginResult` 多了 Promise；另外新增一个内部的取消信号 `CANCELLED`，后面会用到：

``` {.ts #types/plugin .redefine}
export type PluginResult = EffectResult | Promise<unknown>;

export interface PluginObject {
  name?: string;
  inject?: readonly string[];
  apply: (ctx: Context) => PluginResult;
}

export type PluginFunction = ((ctx: Context) => PluginResult) & {
  inject?: readonly string[];
};

export type Plugin = PluginFunction | PluginObject;

export type FiberState = 'waiting' | 'loading' | 'active' | 'failed' | 'disposed';

const CANCELLED = Symbol('cancelled');
```

## 加载中途的依赖变化

异步带来了一个新问题，plugin 在 `await` 期间，它依赖的 provider 可能被卸载。

还是上面的 `slow`，它在 `delay(10)` 里等待，第 5 毫秒时 provider A 被卸载，A 撤销 `tools` 并通知 `slow`，而 `slow` 还在 `loading`。第 5 毫秒之后，`apply` 的剩余部分不应该再把 tool 注册到 A 上，A 已经不存在了，这次加载的结果作废了。

但 runtime 没法中途停下一个 `async` 函数，`delay(10)` 照样会走完，之后的代码照样会执行。runtime 能做的是：

1. 识别出“这次加载已经过期”；
2. 拒绝过期加载后续的 `ctx.effect()`；
3. 等过期的加载真正结束后，再清理它已经注册的 effect。

`Fiber` 为了完成这些工作，增加了三个字段：

``` {.ts #fiber/fields .append}
// export class Fiber {
  #activation = 0;
  #stale = false;
  #run: Promise<void> | null = null;
// }
```

`#activation` 是激活编号，每次开始加载或开始停用都加 1；一次加载会记下开始时的编号，结束时编号变了就说明 Fiber 过期了。`#stale` 表示当前这次激活已经作废。`#run` 保存正在进行的异步加载。

### 第 1 步：识别出过期的加载

`schedule()` 在第 6 章的版本上增加激活编号，并把异步结果交给 `#finishAsync()`：

``` {.ts #fiber/schedule .redefine}
// export class Fiber {
  schedule(): void | Promise<void> {
    if (this.state === 'disposed') return;
    if (!this.#depsReady()) {
      this.state = 'waiting';
      return;
    }
    const token = ++this.#activation;
    this.#stale = false;
    this.state = 'loading';
    this.committed = new Map(this.deps.map((key) => [key, this.runtime.services.get(key)!]));

    let value: PluginResult;
    try {
      value = this.apply!(this.ctx);
      if (!isThenable(value)) this.#adoptResult(value);
    } catch (error) {
      this.#stale = true;
      return this.#failSync(error);
    }
    if (isThenable(value)) {
      this.#run = this.#finishAsync(value, token);
      return this.runtime.track(this.#run);
    }
    this.state = 'active';
  }

  #depsReady(): boolean {
    return this.deps.every((key) => this.runtime.services.has(key));
  }

  async #finishAsync(promise: PromiseLike<unknown>, token: number): Promise<void> {
    const current = () => token === this.#activation && this.state !== 'disposed';
    try {
      const value = await promise;
      if (!current()) return;
      this.#adoptResult(value);
      if (current()) this.state = 'active';
    } catch (error) {
      if (!current()) return;
      this.#stale = true;
      try {
        await this.#trackClosing(this.#teardown());
      } catch (cleanupError) {
        this.runtime.errors.push(cleanupError);
      }
      if (this.state !== 'disposed') this.state = 'failed';
      this.recordError(error);
      this.#detach();
    }
  }
// }
```

`#finishAsync()` 等 `apply` 返回的 Promise 结束后才决定这次加载如何结束，它先用 `current()` 确认自己是否还是当前这次激活，编号需要保持不变，fiber 也不能已经 `disposed`。如果已经过期，比如等待期间依赖被撤走或 plugin 被卸载，那么 Promise 无论成功、失败还是被 `CANCELLED` 打断，都应当直接返回，不处理状态，将结束交给发起停用或卸载的一方。

确认有效后，再看 Promise 的结果。成功时，把返回值注册成 effect（如果有），并把 fiber 标成 `active`。失败时回滚，先把 `#stale` 置为 `true`，这样回滚期间残留的旧 `apply` 再调用 `ctx.effect()` 会被拒绝；然后逆序清理已经注册的 effect。这次回滚同样挂在 `#closing` 上，所以回滚期间如果依赖变化，`deactivate()` 会直接等待，而不会重新清理或让失败的 plugin 重新加载。回滚结束后 fiber 停在 `failed`；如果回滚期间已经被卸载，就保持 `disposed`，Fiber 的错误保存下来。

```text
apply() returns a Promise
        |
        | await
        v
  still current()? ---- no ----> return
        |                       (cleanup handled by whoever stopped it)
       yes
        |
        +---- resolved ----> adopt result, state = active
        |
        +---- rejected ----> #stale = true
                             rollback effects (registered on #closing)
                             state = failed (or stays disposed)
                             recordError, detach
```

### 第 2 步：拒绝过期的 effect

`#assertCanEffect()` 新增一行：

``` {.ts #fiber/assert-effect .redefine}
// export class Fiber {
  #assertCanEffect(): void {
    if (this.state === 'disposed') throw new Error('context is already disposed');
    if (this.state !== 'loading' && this.state !== 'active') {
      throw new Error('cannot create effect on inactive context');
    }
    if (this.#stale) throw CANCELLED; // new: reject stale effects
  }
// }
```

`slow` 在 `delay(10)` 之后调用 `ctx.effect()`，这里抛出 `CANCELLED`，打断 `apply` 的剩余部分，注册就不会落到 A 上。`ctx.get('tools')` 不会报错，它仍然返回 `committed` 里的 A；不过 plugin 如果拿着 A 直接修改、不经过 `ctx.effect()`，runtime 无法管理。

### 第 3 步：等过期的加载结束再清理

第 8 章介绍的 `#shutdown()` 也需要修改。`#release()`、`deactivate()` 和 `dispose()` 不变：

``` {.ts #fiber/shutdown .redefine}
// export class Fiber {
  #shutdown(next: 'waiting' | 'disposed'): void | Promise<void> {
    const pending = this.state === 'loading' ? this.#run : null;
    if (next === 'disposed') this.state = 'disposed';
    this.#activation += 1;
    this.#stale = true;
    const release = () => {
      this.#run = null;
      return this.#release(next);
    };
    return andThen(this.#withdrawServices(), () => (pending ? pending.then(release) : release()));
  }
// }
```

与之前相比多做了三件事，编号加一；标记 `#stale`，使正在进行的加载过期；如果正处在异步加载中，等 `#run` 结束后再清理。

等待是必要的，如果不这样的话，`#release()` 会立即把 fiber 放回 `waiting`；依赖一旦重新就绪，`schedule()` 就开始新一次加载，并把 `#stale` 重置为 `false`。这时旧的 `apply` 还没结束，它之后调用的 `ctx.effect()` 会通过检查、注册到新一次激活里，等于同一个 plugin 同时跑着两份 `apply`。等旧加载结束再清理，`#effects` 里就是这次加载留下的全部记录，新的加载也只会在旧加载退场之后开始。

回到 `slow` 的例子，A 卸载时，`slow` 的 `deactivate()` 让这次加载过期，然后等它结束；第 10 毫秒 `delay` 返回，`ctx.effect()` 抛出 `CANCELLED`，`#finishAsync()` 发现编号已变，直接返回；`#release()` 清理并把 `slow` 放回 `waiting`。之后 provider B 就绪，runtime 再次通知 `slow`，它重新开始一次 `apply`，这次注册到 B 上。

```text
without waiting:
  t=5   A unloaded -> fiber waiting -> B ready -> apply #2 starts (stale = false)
  t=10  apply #1 resumes -> ctx.effect() accepted -> two applies overlap

with waiting (this chapter):
  t=5   A unloaded -> activation += 1, stale = true, wait for #run
  t=10  apply #1 resumes -> ctx.effect() throws CANCELLED -> #finishAsync returns
        #release() -> cleanup -> waiting
  then  B ready -> apply #2 starts fresh -> registers into B
```

### 同步失败

同步 `apply` 报错仍然走第 3 章描述的路径，不经过 `#finishAsync()`。此时 `apply` 还没返回，`#run` 为空，`schedule()` 直接把错误交给 `#failSync()`。如果已经注册的 effect 全是同步的，回滚立刻完成，原始错误抛给 `plugin()` / `install()`；如果其中有异步 disposer，回滚会挂到 `#closing` 上，`plugin()` 正常返回，fiber 在清理期间保持 `loading`，结束后变成 `failed`，错误记入 `runtime.errors`。这些处理与前文没有变化。

## 回到安装顺序

第 9 章只测了同步 plugin。有了异步加载，“谁先完成”也成了变量。最后一个测试把第 9 章的三个 plugin 都改成异步的，每个 plugin 先随机等待 0–4 毫秒再工作；6 种安装顺序各跑 4 轮，其中一半的轮次在随机时刻（多半仍在加载中途）卸载 `tools` plugin，再把同一个 plugin 重新装上。所有运行在 `settle()` 之后都应该得到同样的观察结果。

## 完整的 `src/10-async.ts`

把上面几节的改动合进 runtime，得到 `src/10-async.ts`；完整代码见附录“完整源码”。

``` {.ts file=src/10-async.ts}
<<module>>
```

## 测试

```sh
node --test test/10-async.test.ts
```


## 练习

1. 在 `slow.apply` 的 `await` 前后各打印一次日志，观察取消时两次打印都发生，但注册没有发生。
2. 让 `slow` 在 `await` 之后直接返回一个 disposer，而不调用 `ctx.effect()`。过期时 `#finishAsync()` 不会注册它，这个 disposer 会被执行吗？如果它对应的资源在 `apply` 里已经打开，会留下什么？
3. 删掉 `#shutdown()` 里对 `pending` 的等待，重新运行第二个测试和最后一个测试，解释失败的原因。
