# mini-cordis（五）：独立撤销

前四章的 plugin 只修改自己的状态，或者只往表里加自己的记录。如果两个 plugin 修改同一个共享对象，情况会复杂起来，先卸载的那个如果把值改回旧值，可能覆盖另一个 plugin 的修改。

## 写回旧值的撤销

假设有一个提示符，初值是 `$ `。plugin 只拿到一个“设为某个值”的接口，于是它这样写 disposer：

```ts
let current = '$ ';

const setPrompt = (value: string) => (ctx: Context) => {
  ctx.effect(() => {
    const previous = current;
    current = value;
    return () => {
      current = previous;
    };
  });
};
```

plugin A 设成 `λ> `，plugin B 再设成 `# `，然后按顺序卸载：

```text
initial        current = "$ "
  |
  |  install A   (A saves previous = "$ ")
  v
              current = "λ> "
  |
  |  install B   (B saves previous = "λ> ")
  v
              current = "# "
  |
  |  uninstall A -> writes back "$ "
  v
              current = "$ "        B is still active, but "# " is gone
  |
  |  uninstall B -> writes back "λ> "
  v
              current = "λ> "       A is gone, but its value is back
```

每个 plugin 都返回了撤销操作，每个撤销操作单独看也正确。问题在于撤销记录里保存的是修改前的*快照*。撤销 A 时，它把整个值写回了旧值，连 B 做的修改一起抹掉了。

## 撤销的作用范围

前几章的 `ToolRegistry` 并没有这个问题。A 注册 `run_tests`，B 注册 `list_files`，每个 tool 用名字标识自己。A 的撤销操作删除 `run_tests`，与 B 的 `list_files` 完全无关。

由此看，共享对象的设计者有三种做法。

1. 给每个注册项一个 *identity*，撤销时按 identity 删除。
2. 规定同一项只能由一个 plugin 注册，撞名时后来的 plugin 失败并回滚。
3. 不直接改共享值，让 plugin 提交一条注册，当前值从所有仍有效的注册计算出来。

`ToolRegistry.register()` 同时用了前两种，tool 的名字就是 identity，撤销时按名字删除；名字已被占用时直接报错。`test/05-independence.test.ts` 第一个测试验证两个 plugin 注册不同 tool 时各撤各的。

第三种做法适合这里设想的相继设置场景，最后设置的生效。不是让每个 plugin 携带旧值，而是让共享对象保存每条注册记录，再从仍存在的记录中算出当前值。`scenarios/settings.ts` 里的 `Setting<T>` 就是这样实现的：`register(value)` 追加一条注册并返回只删除这一条的 disposer，`get()` 取最后一条注册，没有注册时返回默认值。

``` {.ts file=scenarios/settings.ts}
import type { Disposer } from '../src/03-failure.ts';

export class Setting<T> {
  #default: T;
  #entries: Array<{ id: number; value: T }> = [];
  #nextId = 1;

  constructor(defaultValue: T) {
    this.#default = defaultValue;
  }

  get(): T {
    const last = this.#entries[this.#entries.length - 1];
    return last ? last.value : this.#default;
  }

  register(value: T): Disposer {
    const entry = { id: this.#nextId++, value };
    this.#entries.push(entry);
    return () => {
      this.#entries = this.#entries.filter((item) => item !== entry);
    };
  }
}
```

回到提示符的例子，plugin A、B 各注册一个值，当前值取最后一条注册。A 卸掉时只删掉 A 那条注册，B 的 `# ` 仍然生效；B 卸掉后才回到默认值 `$ `。撤销操作不再写回旧值，A 的清理也就不会抹掉 B 的修改。

## 冲突与整体回滚

第二种做法还有一个好处，撞名会直接让后来的 plugin 加载失败，不会出现两个 plugin 同时占着同一项。比如 plugin A 已经注册了 `run_tests`，plugin B 加载时先注册 `list_files`，随后尝试注册 `run_tests` 被拒绝，于是 B 这次加载失败。第 3 章的失败回滚会撤销 B 已经完成的修改，把 `list_files` 也撤掉，而 A 的 `run_tests` 不受影响。这样冲突只影响后来者 B，B 以整体失败退场，不会留下半截注册，A 的现有状态也保持完整。

过程如下：

```text
A:  [ run_tests ] ---------------------------------------> [ run_tests ]  unchanged

B:  [ list_files ] --OK-----------> register run_tests --x rejected
        ^                                  |
        +------- rollback -----------------+  list_files removed
```

Runtime 只负责在正确的时机调用 plugin 提供的 disposer，但无从判断 disposer 的行为是否正确，因此接口设计者和 plugin 作者要遵守同一条约定，撤销操作只对自己 effect 留下的东西做；若绕过注册接口直接改其他对象，runtime 设计上即不承担任何后果。

## 测试

```sh
node --test test/05-independence.test.ts
```


## 练习

1. 给 `Setting` 增加 `replace(value)`，替换调用者自己那条注册的值，而不是新增一条。实现后确认它和 `register()` 返回的撤销操作可以共存，任意卸载顺序下最终值都相同。
2. 先给 `ToolRegistry` 增加一个返回内部 `#tools` 的调试方法，再写一个 plugin 绕过 `register()` 直接对它 `set`/`delete`。观察卸载后残留状态，并说明为什么 `register()` 的 disposer 接管不了这种改动。
