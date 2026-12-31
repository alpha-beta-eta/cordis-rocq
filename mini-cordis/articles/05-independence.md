# mini-cordis（五）：独立撤销

前四章的插件只修改自己的状态，或者只往表里加自己的记录。如果两个插件修改同一个共享对象，情况会复杂起来，先卸载的那个如果把值改回旧值，可能覆盖另一个插件的修改。

## 写回旧值的撤销

假设有一个提示符，初值是 `$ `。插件只拿到一个“设为某个值”的接口，于是它这样写 disposer：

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

插件 A 设成 `λ> `，插件 B 再设成 `# `，然后按顺序卸载：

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

每个插件都返回了撤销操作，每个撤销操作单独看也正确。问题在于撤销记录里保存的是修改前的**快照**。撤销 A 时，它把整个值写回了旧值，连 B 做的修改一起抹掉了。

## 撤销的作用范围

前几章的 `ToolRegistry` 并没有这个问题。A 注册 `run_tests`，B 注册 `list_files`，每个 tool 用名字标识自己。A 的撤销操作删除 `run_tests`，与 B 的 `list_files` 完全无关。

由此看，共享对象的设计者有三种做法。

1. 给每个注册项一个身份，撤销时按身份删除。
2. 规定同一项只能由一个插件注册，撞名时后来的插件失败并回滚。
3. 不直接改共享值，让插件提交一条注册，当前值从所有仍有效的注册计算出来。

`ToolRegistry.register()` 同时用了前两种，tool 名就是身份，撤销时按名字删除；名字已被占用时直接报错。`test/05-independence.test.ts` 第一个测试验证两个插件注册不同 tool 时各撤各的。

`scenarios/settings.ts` 把提示符改成第三种：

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

插件 A、B 各注册一个值。当前值取最后一条注册，A 卸掉后只剩 B 的 `# `，B 卸掉后回到默认值 `$ `。每个插件的撤销操作只删自己的注册项。

## 冲突与整体回滚

如果插件 B 先注册 `list_files`，再注册 A 已经注册过的 `run_tests`，第二次注册会报错。B 还在加载，第 3 章的失败回滚会撤掉它已经注册的 `list_files`，A 的 `run_tests` 不受影响。

runtime 只负责在正确的时机调用插件交回的 disposer，至于 disposer 撤得对不对，它无从判断。因此接口设计者和插件作者要遵守同一条约定，撤销操作只碰自己 effect 留下的东西；绕过注册接口直接改别人对象的，后果由插件作者自己承担。

## 测试

测试直接导入第 3 章的 `src/03-failure.ts`。

```sh
node --test test/05-independence.test.ts
```


## 练习

1. 给 `Setting` 增加 `replace(value)`，替换调用者自己那条注册的值，而不是新增一条。实现后确认它和 `register()` 返回的撤销操作可以共存，任意卸载顺序下最终值都相同。
2. 先给 `ToolRegistry` 增加一个返回内部 `#tools` 的调试方法，再写一个插件绕过 `register()` 直接对它 `set`/`delete`。观察卸载后残留状态，并说明为什么 `register()` 的 disposer 接管不了这种改动。
