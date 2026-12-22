# Cordis 的想法（一）：效应与逆

Cordis 是一个用 TypeScript 写的插件框架，Koishi 等项目建在它上面。它最显眼的承诺是：插件可以随时装上、随时卸掉，程序不用重启；卸掉之后，系统回到好像从来没装过它的样子。热重载、插件市场里的一键安装和移除，都靠这一条。

这个系列想讲清楚 Cordis 靠什么兑现这个承诺。文中说的 Cordis 指上游 cordiverse/cordis 的当前版本；DeepSeek Harness（dsh）自带的那份 Cordis 停在更早的版本，又有自己的改动，个别地方和上游不同，涉及时会注明。第一篇只讲最基本的一个想法：

> 插件做的每一件事，都同时交出撤销它的办法。

## 效应

插件装上之后会对外界做一些事：登记一条命令，监听一个事件，开一个端口，起一个定时器，改一项设置。这些对外界的改变，我们叫它**效应**。

插件本身不过是一段代码。所谓"卸掉一个插件"，真正要做的是把它的效应都撤掉：命令删掉，监听取消，端口关上，定时器停下，设置改回去。只要效应撤干净了，插件就算走了；剩下一个效应没撤，系统就带着它的痕迹继续跑，比如一个已经卸掉的插件，它的定时器还在每秒打一行日志。

## 逆

撤销一个效应的办法，我们叫它这个效应的**逆**。

谁知道一个效应该怎么撤？运行时不知道。开端口的逆是关端口，起定时器的逆是 `clearInterval`，登记命令的逆是把命令删掉，这些只有做这件事的那段代码才清楚。所以 Cordis 的做法是：**谁做，谁交出逆**。运行时不必懂每一种效应，它只负责把逆收好，卸载的时候一一调用。

在 Cordis 里，这个约定体现为 `ctx.effect`：

```ts
export function apply(ctx: Context) {
  ctx.effect(() => {
    const timer = setInterval(() => console.log('tick'), 1000)
    return () => clearInterval(timer)
  })
}
```

传给 `ctx.effect` 的函数做两件事：先把事情做了，再返回撤销它的函数。插件被卸掉时，Cordis 调用这个返回的函数。

Cordis 自带的 API 大多就是这个形状。比如 `ctx.on` 监听事件，它返回一个函数，调用它就取消这次监听：

```ts
const dispose = ctx.on('message', (session) => { /* ... */ })
// 插件卸掉时自动取消；想提前取消，也可以自己调用
dispose()
```

`ctx.on` 在内部就是一个 `ctx.effect`：把一个新的监听记录放进列表，返回"把这条记录从列表里删掉"。一个效应可以提前单独撤销，也可以等插件卸载时统一撤销，用的是同一个逆。

（上游 Cordis 已把 `Context` 上的 `ctx.on`、`ctx.emit` 等事件方法标为弃用（#478，2026-12-20），仍然能用；新的写法是由提供事件的服务用 `EventEmitter` 定义自己的事件，插件写成 `ctx.bot.on('message', ...)` 这样。监听照样登记在调用它的插件身上，返回的同样是撤销函数。上游还把装插件的 `ctx.plugin` 改名为 `ctx.use`，旧名同样弃用。dsh 自带的 Cordis 没有这些变化：只有 `ctx.plugin`，`ctx.on` 也没有弃用。本系列沿用 `ctx.on`、`ctx.plugin` 的写法。）

## 逆和效应一起诞生

为什么 API 是"做完之后返回逆"，而不是让插件分别写好"安装做什么"和"卸载做什么"？

因为逆常常要用到做这件事那一刻才知道的东西。

- 起定时器的逆要用到定时器的编号，编号是 `setInterval` 返回的。
- "把提示符设成 `λ> `"的逆不是一个固定的操作，而是"把提示符改回原来的值"。原来是什么，要在改之前读出来。
- 监听的逆要删掉的是"我放进去的那一条"，而不是"一条长得像我的"。同一个处理函数可以被登记两次，两次的逆各删各的。

这些信息在做的时候顺手就有，过后再找就难了。让效应和它的逆在同一个地方、同一个时刻生成，是最自然的做法。

## 逆面对的是撤销那一刻的世界

还有一个容易忽略的地方：逆是在**卸载的时候**调用的，而在插件装上和卸掉之间，别的插件也在做事。

所以逆不能是"把世界恢复成我装上之前的快照"。假设插件 a 装上时命令表是空的，它登记了 `ls`；之后插件 b 登记了 `git`。现在卸掉 a，如果按快照恢复，命令表回到空的，b 的 `git` 也跟着没了。正确的逆只做一件事：删掉 `ls`，表里别的东西一概不碰。

逆是"对撤销那一刻的状态做一个修改"，而不是"把状态整个换掉"。这样别的插件在这期间做的事才能保留下来。

## 用几十行代码看一遍

下面用 Racket 把这个想法写出来。不熟悉 Racket 也没关系：`define` 是定义，`lambda` 是匿名函数，`hash-set!` 和 `hash-remove!` 是往表里放东西和删东西。

外界是两张表，插件是一个名字加上它攒下的逆：

```racket
(define commands (make-hash))
(define settings (make-hash (list (cons 'prompt "$ "))))

(struct plugin (name [undos #:mutable]))
```

运行时只有两个动作。`perform!` 让插件做一件事，把交回来的逆收好；`dispose!` 把收好的逆逐个调用：

```racket
;effect 是一个函数: 调用它就做这件事, 并返回撤销它的办法
(define (perform! p effect)
  (define undo (effect))
  (set-plugin-undos! p (cons undo (plugin-undos p)))
  undo)

(define (dispose! p)
  (for-each (lambda (undo) (undo)) (plugin-undos p))
  (set-plugin-undos! p '()))
```

运行时完全不知道效应是什么，它只管收逆和调用逆。知道怎么撤的是效应自己：

```racket
;登记一条命令. 逆只删掉这一条, 不碰表里别的东西.
(define (add-command name text)
  (lambda ()
    (hash-set! commands name text)
    (lambda () (hash-remove! commands name))))

;修改一项设置. 逆要用到修改之前的值, 所以它只能在做的那一刻生成.
(define (set-setting key value)
  (lambda ()
    (define old (hash-ref settings key))
    (hash-set! settings key value)
    (lambda () (hash-set! settings key old))))
```

这和上面的 `ctx.effect` 是同一个形状：外层的 `lambda` 是"做"，它返回的内层 `lambda` 是"撤"。`set-setting` 里的 `old` 是在做的那一刻读出来的，被内层的逆记住了。

试一下：

```racket
(perform! a (add-command "ls" "列出文件"))
(perform! b (add-command "git" "版本控制"))
(dispose! a)
;命令表里剩下 git

(perform! a (set-setting 'prompt "λ> "))
(dispose! a)
;提示符回到 "$ "
```

卸掉 a，b 的命令还在；a 改过的提示符也回到了原样。完整的代码在 [01-effect.rkt](01-effect.rkt)，`racket 01-effect.rkt` 可以直接运行。

## 只有逆还不够

每件事都交出逆，是插件能干净卸载的第一个条件，但不是全部。上面的代码里藏着一个反例：两个插件改同一项设置。

```racket
(perform! a (set-setting 'prompt "λ> "))   ;a 记下的原值是 "$ "
(perform! b (set-setting 'prompt "# "))    ;b 记下的原值是 "λ> "
(dispose! a)   ;提示符变成 "$ "，b 设的 "# " 被冲掉了
(dispose! b)   ;提示符变成 "λ> "，a 已经卸掉了，它的值却回来了
```

每个逆单独看都没错，它确实撤掉了自己做的那次修改。问题在于 a 的逆碰到了 b 留下的东西。命令表没有这个问题，是因为 a 和 b 登记的是两条不同的命令，各自的逆只碰自己那一条。

什么样的效应可以放心地交给各个插件各自撤销，是这个系列后面"互不干扰"一篇要讲的事。在那之前，还有两件事要先说清楚：一个插件做了好几件事时，按什么顺序撤（下一篇）；加载到一半失败了怎么办。

## 小结

- 插件对外界的改变叫效应；卸掉插件，就是撤掉它的全部效应。
- 怎样撤销一个效应，只有做它的代码知道，所以由它交出逆，运行时只负责收好和调用。Cordis 里就是 `ctx.effect` 的返回值，`ctx.on` 返回的取消函数也是这样来的。
- 逆和效应在同一时刻生成，因为逆常常要用到做的那一刻才有的信息：编号、原值、"我放进去的是哪一条"。
- 逆修改的是撤销那一刻的状态，而不是恢复快照，别的插件在这期间做的事才能留下来。
- 每件事都有逆，还不足以保证卸载干净；还要求各个插件的逆互不干扰。
