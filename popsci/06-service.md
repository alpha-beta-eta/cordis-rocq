# Cordis 的想法（六）：服务

前五篇讲的是一个插件：它怎样做事，怎样撤销，几个插件在同一张表上怎样各撤各的。从这一篇开始讲插件之间的合作。

一个记录日报的插件 report，需要一个能存东西的数据库；数据库由另一个插件 database 提供。report 怎样拿到 database 提供的东西？Cordis 的回答是：

> 插件之间只通过服务共享东西：一方提供，另一方声明要用。

## 服务是什么

在 Cordis 里，database 这样写：

```ts
export const name = 'database'

export function apply(ctx: Context) {
  const db = openDatabase()
  ctx.provide('database', db)
  ctx.effect(() => () => db.close())
}
```

report 这样写：

```ts
export const name = 'report'
export const inject = ['database']

export function apply(ctx: Context) {
  ctx.database.save('启动时间', '09:00')
}
```

`ctx.provide` 把一个值以 `database` 这个名字放进 Cordis 的服务表；report 用 `inject` 声明自己要用 `database`，之后就能通过 `ctx.database` 拿到它。

就这么简单。但这个约定里有三样东西，单独看都不起眼，合起来就是后面几篇的基础。

## 服务有主人

`ctx.provide` 本身就是一个效应，和第一篇讲的 `ctx.on` 一样：做的是"把服务放进服务表"，逆是"把它拿出来"。它登记在 database 插件身上。

于是服务有了主人。database 卸掉时，它的服务跟着被收回；database 加载失败时，已经提供的服务也会在回滚中被撤掉。前五篇讲的一切，逆、顺序、回滚、看起来一样、互不干扰，对服务原样成立。服务名只能有一个主人，这正是第五篇里的"做法二"。

对比一下另一种常见的做法：database 把数据库对象挂在一个全局变量上，report 直接去读。这个全局变量没有主人。database 卸掉了，变量多半还在，指着一个已经关了的数据库；即使 database 记得把它清掉，report 手里早就留了一份引用，没有人知道它还在用。

## 用的人要声明

另一半约定在使用的一方：要用哪个服务，得先在 `inject` 里写出来。

这看起来像是多此一举，用到的时候直接去取不就行了？Cordis 偏不让：没有声明就访问 `ctx.database`，会直接抛错，说不能在没有 inject 的情况下访问这个属性。

要求声明，是因为声明让运行时**知道谁在用谁**。有了这张依赖关系，运行时才能回答这些问题：

- report 要用 database，database 还没装好，report 该怎么办？（第七篇）
- 要卸掉 database，可 report 还在用它，该怎么办？（第八篇）
- database 换了一个新版本，report 怎样跟上？（第九篇）

如果使用者可以不打招呼就去取，这些问题运行时一个都答不了，因为它根本不知道 report 和 database 之间有关系。

## 用的人不在乎是谁提供的

还有一个好处是顺带的：report 只认 `database` 这个名字，不认识 database 这个插件。今天提供 `database` 的是一个用 SQLite 的插件，明天换成用 MySQL 的，report 一行都不用改。

插件之间不直接引用对方，只通过服务名相遇。哪个插件提供某个服务，是装插件的人决定的，不是写插件的人。

## 用代码看一遍

服务表记下每个服务的主人和值。提供服务是一个效应，逆是把它从表里拿走：

```racket
(define services (make-hash))

(define (provide! p name value)
  (perform! p (lambda ()
                (when (hash-has-key? services name)
                  (error "服务已经有人提供了" name))
                (hash-set! services name (cons p value))
                (lambda () (hash-remove! services name)))))
```

使用服务时，先看插件有没有声明：

```racket
(define (use p name)
  (unless (member name (plugin-inject p))
    (error (format "~a 没有声明要用 ~a" (plugin-name p) name)))
  (cdr (hash-ref services name)))
```

database 提供服务，report 声明后使用，sneaky 没声明就去拿，最后卸掉 database：

```
database 服务的提供者: database
sneaky: sneaky 没有声明要用 database
卸掉 database 之后, 服务的提供者: 没有
```

完整的代码在 [06-service.rkt](06-service.rkt)。

这段代码故意留了一个洞：database 卸掉以后，report 怎么样了？它还被当作"装好了"，可它依赖的服务已经不在了。补上这个洞，是接下来两篇的事。

## 小结

- 插件之间只通过服务共享东西：一方用 `ctx.provide` 提供，另一方在 `inject` 里声明后通过 `ctx` 使用。
- `ctx.provide` 是一个效应，服务因此有了主人，主人卸掉或加载失败时服务随之收回；前五篇的机制对服务原样成立。
- 使用者必须声明，Cordis 不许没有 `inject` 就访问服务。声明让运行时知道谁依赖谁，这是后面几篇的基础。
- 使用者只认服务名，不认提供者；提供者可以换，使用者不用改。
