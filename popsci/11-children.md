# Cordis 的想法（十一）：父子插件与事件里的效应

到目前为止，插件的效应都是在加载时做的：`apply` 跑完，插件做过的事也就定下来了，卸载时把它们一一撤掉。这一篇讲两种不那么整齐的情况：

- 插件在加载时又装了别的插件；
- 插件加载完以后，在响应事件的时候还要做事。

Cordis 对两者的回答是同一个：

> 它们都是插件的效应，生命期套在插件里面；它们也可以单独撤销。

## 插件里装插件

一个插件可以在 `apply` 里调用 `ctx.plugin`，再装别的插件：

```ts
export function apply(ctx: Context) {
  ctx.plugin(GitCommands)
  ctx.plugin(ShellCommands)
}
```

这样的 toolkit 插件把两个小插件打包在一起，用户装一个就有了两套命令。被装进来的叫**子插件**。（`ctx.plugin` 已标为弃用，新名字是 `ctx.use`，用法相同；本系列沿用旧名。）

子插件的生命期跟着父插件：父插件卸掉，子插件也跟着卸掉。这不需要什么新机制。"装上一个子插件"本身就是父插件的一个效应，它的逆是"卸掉这个子插件"。Cordis 内部正是这样做的：`ctx.plugin` 把子插件的卸载登记成父插件身上的一个效应。

于是前面各篇的规则自动适用：父插件卸载时，按登记的逆序启动各个逆，轮到这一项就卸掉子插件，子插件再按它自己的栈撤掉它做过的事；父插件加载失败回滚时，已经装上的子插件也会被卸掉。整个结构像一棵树，卸掉一个节点，它下面的整棵子树都跟着走。

子插件也可以单独卸掉：`ctx.plugin` 返回子插件的句柄，调用它的 `dispose()`，子插件就卸掉了，父插件身上的那一项也随之移除，父插件本身不受影响。

## 事件里做的事

再看另一种情况。watcher 插件在每个 agent 开始工作时，给它加一段提示，比如当前的工作目录；agent 结束时，把这段提示拿掉。

这件事不是在加载时做的，加载时还没有任何 agent。它是在事件处理器里做的，每来一个 agent 做一次，做的次数事先不知道。

如果处理器直接去改提示表，不经过 Cordis，那么这些改动就不在插件的效应列表里。watcher 卸掉时，Cordis 只会取消它的事件监听，那些已经加上的提示没人管，就留下了。

正确的做法是在处理器里也用 `ctx.effect`：

```ts
ctx.on('agent/start', (agent) => {
  const dispose = ctx.effect(() => agent.prompts.add('当前目录: ~/work'))
  agent.on('end', dispose)
})
```

`ctx.effect` 不只能在加载时调用，插件运行期间随时都可以。每次调用，都在插件身上登记一个新的效应。它有两种结束方式，哪个先到算哪个：

- agent 结束了，调用 `dispose`，单独撤掉这一个效应；
- watcher 插件卸掉了，Cordis 撤掉它身上所有还没撤的效应，包括每个 agent 的提示。

（"运行期间"指插件正在加载、已经加载好或正在更新配置。插件开始卸载以后再调用 `ctx.effect`，Cordis 会抛出 `NOT_LIVE` 错误；异步的处理器可以先看一眼 `ctx.fiber.isLive`。dsh 自带的 Cordis 抛的是 `INACTIVE_EFFECT`，也没有 `isLive`。）

也可以在处理器里调用 `ctx.plugin`，每个 agent 装一个子插件，道理相同：一次响应就是插件身上的一个子效应，可以单独撤，也随插件一起撤。

## 生命期一层套一层

两种情况合起来，就是 Cordis 的一个基本形状：**每样东西的生命期，都套在创建它的那个插件的生命期里面。**

子插件活不过父插件；事件里做的事活不过做它的插件。反过来，里面的可以先结束：子插件可以单独卸掉，事件里的效应可以单独撤掉。外面的结束时，会把里面还没结束的全部收拾掉。

这和第一篇的想法是一脉相承的：插件做的每件事都交出撤销它的办法，装子插件、在事件里做事也不例外。只要都经过 `ctx.plugin` 或 `ctx.effect`，就没有什么能逃出这棵树。

## 单独卸掉的边界

子插件可以单独卸掉，但有一个地方要小心：**加载时装上的子插件**。

toolkit 在 `apply` 里装上了 git 和 shell。如果有人单独卸掉 git，toolkit 现在只剩 shell。之后 toolkit 如果因为依赖变化而重新加载，`apply` 会再跑一遍，git 又被装了回来。也就是说，同样的操作，最后有没有 git，取决于 toolkit 中间有没有重新加载过。

事件里创建的子插件和效应没有这个问题：重新加载时，处理器不会替过去的事件再做一遍。所以需要单独撤掉的东西，应当在事件处理器里或者 `ctx.effect` 里动态创建；加载时装上的子插件，就让它跟着父插件走。

## 用代码看一遍

装子插件是父插件的一个效应，逆是卸掉子插件。返回的函数用来提前单独卸掉它，同时把这一项从父插件的逆里拿掉：

```racket
(define (spawn! parent child)
  (define undo
    (perform! parent (lambda ()
                       (install! child)
                       (lambda () (dispose! child)))))
  (lambda ()
    (set-plugin-undos! parent (remove undo (plugin-undos parent)))
    (undo)))
```

toolkit 在加载时装上两个子插件；watcher 在每个 agent 开始时用 `spawn!` 做一件事，agent 结束时调用返回的函数：

```racket
(define (agent-start! agent)
  (define reaction
    (make-plugin (format "watcher/~a" agent)
                 (lambda (q) (perform! q (add-prompt agent "当前目录: ~/work")))))
  (hash-set! stoppers agent (spawn! watcher reaction)))

(define (agent-end! agent)
  ((hash-ref stoppers agent))
  (hash-remove! stoppers agent))
```

运行结果：

```
装上 toolkit
  命令: (git shell)  提示片段: ()
卸掉 toolkit
  命令: ()  提示片段: ()
watcher 运行中, 两个 agent 开始工作
  命令: ()  提示片段: (a1 a2)
a1 结束
  命令: ()  提示片段: (a2)
卸掉 watcher
  命令: ()  提示片段: ()
```

a1 结束时只撤掉了它自己的那一段；watcher 卸掉时，还没结束的 a2 也被收拾干净。完整的代码在 [11-children.rkt](11-children.rkt)。

## Cordis 现在不这样做

这一节是本系列对 Cordis 的建议，不是 Cordis 现在的行为。

Cordis 允许单独卸掉任何子插件，包括加载时装上的，真实的插件里也大量这样用。我们不建议禁止，但建议在文档里写明上面那条约定：加载时装上的子插件不单独卸掉；需要单独回收的，在事件处理器里或 `ctx.effect` 里动态创建。

## 小结

- 插件可以在 `apply` 里用 `ctx.plugin` 装子插件。装子插件是父插件的一个效应，逆是卸掉它，所以子插件随父插件卸载、随父插件回滚。
- 事件处理器里做的事也要经过 `ctx.effect`（或 `ctx.plugin`）。它们登记在插件身上，可以单独撤销，也会在插件卸载时一并撤掉。
- 每样东西的生命期都套在创建它的插件里面：里面的可以先结束，外面的结束时收拾掉里面剩下的。
- 加载时装上的子插件不宜单独卸掉，否则结果取决于父插件有没有重新加载过；需要单独回收的东西应在事件里动态创建。
