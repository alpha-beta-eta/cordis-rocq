# 测试看守 (2026-12-28)

第一个从零写的 EDSL 插件, 不是改写: 监视一个目录, 文件改动后自动跑测试命令, 给 agent 三个工具 (`testwatch_status`、`testwatch_run`、
`testwatch_pause`), 有 webServer 时另有状态页 `/testwatch`. 程序在 `racket/testwatch.rkt` (只有 Racket 版), 载荷是 `state.cjs` (资源: 去抖、
串行地跑、记最近一次结果) 与 `payload.cjs` (工具、状态页、监视的处理器).

配置在条目的 `config` 里, 前两项必填:

```yaml
dir: /abs/path/to/project/src   # 递归监视, 也是命令的工作目录
command: [npm, test]            # 直接启动, 不经 shell
ignore: [.git, node_modules]    # 可省: 忽略的目录名, 写了就替换默认的
```

## 行为

- 改动停 300 毫秒后跑一次, 至多一个在跑; 10 分钟没跑完就终止. 默认忽略 `.git`、`node_modules`、`coverage`、`dist`、`out`、`.cache`.
- 测试自己往监视的目录写文件时, 连续两次运行期间改的是同一批文件就不再跟, 状态里写明.
- 命令只从配置读, 没有工具能改: 否则 agent 能借它绕过宿主的审批运行任意命令.
- 是否暂停是持久数据. 切换会重启插件, 所以最近的结果随之清空.
- 卸载时终止在途的测试进程, 关闭监视器.

## 检查

- `test/testwatch.mjs` (11 项, 真的监视器与子进程): dsh 4.2.1、dsh 4.3.0、上游 rc.16、fork 的 rc.16+fork.13、兼容包 4.2.1+fork.14 都过.
- 真实宿主 dsh 0.3.0-rc.4 与换上兼容包的同一份, 结果一致:
  `DSH_HOST=dsh-host-03 ALLOW_RISK=1 sh run.sh testwatch scenarios/edsl-testwatch.json link:<本目录的绝对路径>` (在 `checker/real/` 下).
- 真实宿主 dsh 0.4.0-rc.1 (`DSH_HOST=dsh-host-040`, 2026-12-29): 结果与 0.3.0-rc.4 一致, 打好的包也一致.
- 证书: 合流 (反应除外), 没有 ✗.
- 没有查: 模型真的来调用这些工具; Windows 与 macOS 上的监视.

## 写的时候看到的

作者是熟悉这个仓库的 AI, 所以下面不能说明外人学起来怎样.

顺手的:

- 程序第一次就通过了全部静态检查. 60 行里没有一行清理代码, 卸载时进程与监视器都收干净.
- 端口不在时子插件自己等着. 状态页写成 inject `webServer` 的子插件就够了, webServer 来去不影响外层, 也不丢结果; 若在外层写 `#:optional`,
  它每次来去都会重启外层. 教程只讲了 `#:optional`, 没有讲这种写法.

不顺的:

1. **写数据必重启.** 切换暂停会丢掉内存里的结果. 语言里没有"跨重启保留、但不持久"的状态.
2. **主要逻辑仍在载荷里.** 去抖、串行、自触发的判断约 80 行 JS, 分析器一概看不见. 这个插件容易写错的地方恰好在这里.
3. **配置没有声明.** 每个字段要手写"不在就 `fail`", 类型在载荷里再查一遍. 已补上: 头部的 `#:config` 与 `(cfg <- read config)`
   (REFERENCE.md 3.1), 载荷里只剩"不能为空"两项检查. `ignore` 是补上以后加的, 程序里只多一行声明.
4. **没有给作者的测试工具.** 测试的前 60 行是桩宿主与等待静止, 各个改写的测试里也各有一份. 已补上 (2026-12-29): `runtime/testkit.js`
   (REFERENCE.md 9.5), 这个插件的测试已改用它; 各个改写的测试没有改.
5. **打包要照抄.** `index.mjs` 要逐个转出适配层的字段, 载荷路径相对 `edsl/`, 插件离不开这个仓库, 还不能单独发布. 已补上 (2026-12-29): `node pack.mjs dsh/testwatch` 写出自足的包 (REFERENCE.md 1.4). 打好的包 (`npm pack` 再解开的)
   在真实宿主 dsh 0.3.0-rc.4 上跑同一个场景, 与从仓库装的结果一致.

查出的错:

- fork 线上条目配置更新后插件仍读到旧值, 已修 (edsl/FREER.md 33.7).
- REFERENCE.md 9.2 把适配层的 `resources` 写成函数, 实际是对象, 已改.
