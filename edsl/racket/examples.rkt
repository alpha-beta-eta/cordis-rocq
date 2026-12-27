#lang s-exp "lang.rkt"
;;; 示例插件. 同一组插件在 ../ocaml/examples.ml 中用 OCaml 版写了一遍, 两边生成的 AST 与 JS 应逐字相同.

;; 提供工具注册表. F 是冻结的元数据; 工具本身是贡献. 导出 tools, 别的插件才看得见 (键卫生: 默认私有).
(define-plugin tools-host
  #:export (tools)
  (provide tools (record [kind "tools"])))

;; 提供配置. 别的插件以可选依赖读取它.
(define-plugin config
  #:export (config)
  (provide config (record [enabled #t] [prefix "pet"])))

(define-plugin shell
  #:inject (tools)
  (put tools (record [name "ls"] [public #t] [prio 0] [exec (js "payload/echo.js" "ls")]))
  (put tools (record [name "cat"] [public #t] [prio 0] [exec (js "payload/echo.js" "cat")])))

;; 有条件生效的贡献: 由宿主的 view 判断 ls 是否存在, 启动程序本身不去查.
(define-plugin alias
  #:inject (tools)
  (put tools (record [name "dir"] [public #t] [prio 0] [alias "ls"] [when "ls"])))

(define-plugin pet-helper
  #:inject (tools)
  (put tools (record [name "pet-help"] [public #t] [prio 0] [exec (js "payload/echo.js" "pet-help")])))

;; 可选依赖, 资源, 运行期反应, spawn.
(define-plugin pet
  #:inject (tools)
  #:optional (config)
  (cfg <- read config)
  (when (present? cfg)
    (when (field cfg enabled)
      (put tools (record [name (field cfg prefix)] [public #t] [prio 1]
                         [exec (js "payload/echo.js" (field cfg prefix))]))))
  (resource "payload/timer.js" "pet")
  (on "agent/created" (ev)
    (put tools (record [restrict (field ev agent)] [deny "rm"])))
  (spawn pet-helper))

;; 运行时的原语 (edsl/PRIMITIVES.md): 一个周期计时器, 一个单次计时器. 逆由运行时给出, 不是载荷义务;
;; 回调是载荷闭包, 第一次到时才构造. 插件卸载即停.
(define-plugin ticker
  #:inject (tools)
  (resource interval 1000 (js "payload/tick.js" "beat"))
  (resource timeout 50 (js "payload/tick.js" "once"))
  (put tools (record [name "ticker"] [public #t] [prio 0] [exec (js "payload/echo.js" "ticker")])))

;; 长寿子进程 (edsl/PRIMITIVES.md): 获取即启动, 卸载即终止整棵进程树. 环境只进子进程; 载荷经句柄拿到
;; 它的管道, 工具第一次被调用时才构造.
(define-plugin daemon
  #:inject (tools)
  (p <- resource process "node"
       (list "-e" "process.stdout.write(String(process.env.EDSL_TAG));process.stdin.pipe(process.stdout)")
       (record [env (record [EDSL_TAG "daemon:"])]))
  (put tools (record [name "daemon"] [public #t] [prio 0] [exec (js "payload/pipe.js" p)])))

;; 调用期作用域: 工具在调用期起的短命子进程归作用域所有, 调用结束即释放; 插件卸载时作用域关闭,
;; 在途调用的子进程随之终止. put 用到句柄, 所以先作废工具, 再关作用域.
(define-plugin runner
  #:inject (tools)
  (c <- resource calls)
  (put tools (record [name "run"] [public #t] [prio 0] [exec (js "payload/run.js" c)])))

;; 监听端口的 HTTP 服务器: 端口 0 由系统选; 处理器是载荷闭包, 第一个请求到来时才构造. 卸载即停止监听,
;; 还开着的连接一并销毁. 工具交出实际的地址.
(define-plugin web
  #:inject (tools)
  (s <- resource listen 0 (js "payload/hello.js" "hello"))
  (put tools (record [name "web"] [public #t] [prio 0] [exec (js "payload/url.js" s)])))

;; 出站的 WebSocket 连接: 连上才算获取到, 连不上即加载失败; 卸载即关闭.
(define-plugin link
  #:inject (tools)
  (w <- resource connect "ws://127.0.0.1:18644/edsl")
  (put tools (record [name "link"] [public #t] [prio 0] [exec (js "payload/wsend.js" w)])))

;; 文件监视器: 路径不存在即加载失败; 处理器是载荷闭包, 第一个事件到来时才构造. 卸载即关闭, 之后不再有事件.
(define-plugin watcher
  #:inject (tools)
  (resource watch "/tmp/edsl-watch" (js "payload/seen.js" "watcher") (record [recursive #t]))
  (put tools (record [name "watched"] [public #t] [prio 0] [exec (js "payload/echo.js" "watched")])))

;; Worker 线程: 脚本相对 edsl/, data 交给线程的 workerData. 卸载即 terminate, 线程里的句柄随线程拆除关掉.
(define-plugin pool
  #:inject (tools)
  (w <- resource worker "payload/square.js" (record [data (record [factor 3])]))
  (put tools (record [name "square"] [public #t] [prio 0] [exec (js "payload/ask.js" w)])))

;; 裸 TCP 服务器 (edsl/PROTOTYPE.md 10.56): 同 listen, 每个连接交给处理器. 工具交出实际的地址.
(define-plugin echo
  #:inject (tools)
  (s <- resource tcp 0 (js "payload/echo-tcp.js" "echo"))
  (put tools (record [name "echo"] [public #t] [prio 0] [exec (js "payload/addr.js" s)])))

;; 后端挂了即失败 (10.56): crash 为真时子进程自己退出, backend 按外部失败卸载, 它登记的工具随之撤回.
(define-plugin backend
  #:inject (tools)
  (p <- resource process "node" (list "-e" "process.stdin.resume()") (record [crash #t]))
  (put tools (record [name "backend"] [public #t] [prio 0] [exec (js "payload/pid.js" p)])))

;; 持续的外部读取 (edsl/PROTOTYPE.md 10.58): 工具表里以 mcp__ 开头的名字, 表一变就重新问, 变了即重载, 工具交出的列表随之更新.
;; 前缀把自己登记的 lister 排除在外: 回答若含自己的贡献, 每次重载都会改变回答, 永不停.
(define-plugin lister
  #:inject (tools)
  (ts <- read (world (record [kind "tools"] [prefix "mcp__"])) #:live)
  (put tools (record [name "lister"] [public #t] [prio 0] [exec (js "payload/echo.js" ts)])))

;; 出站连接带重连策略 (10.56): 断开后按 50, 100, 200 毫秒重试三次, 都连不上才算最终关闭, 那时 relink 失败.
(define-plugin relink
  #:inject (tools)
  (w <- resource connect "ws://127.0.0.1:18644/edsl"
       (record [reconnect (record [delay 50] [tries 3])] [crash #t]))
  (put tools (record [name "relink"] [public #t] [prio 0] [exec (js "payload/wsend.js" w)])))

;; 键卫生 (edsl/PROTOTYPE.md 10.18): vault 私有地提供 secret, 只有它 spawn 的 vault-reader 看得见 (#:local);
;; 两个 vault 实例各有各的 secret, 互不相干.
(define-plugin vault-reader
  #:local (secret)
  (s <- read secret)
  (put secret (record [reader (field s kind)])))

(define-plugin vault
  #:provide (secret)
  (provide secret (record [kind "vault"]))
  (spawn vault-reader))

;; 也导出 tools, 优先级 1 高于 tools-host 的 0: 它在场时导出名 tools 解析到它, 依赖者改绑.
(define-plugin tools-mirror
  #:export ([tools 1])
  (provide tools (record [kind "mirror"])))

;; 外部读取 (errors/Async.v 的 EExt, edsl/PROTOTYPE.md 10.20): 向外部世界问一次, 按回答走不同的分支. 回答由运行时的
;; 世界给出, 一次运行里同一个请求同一个回答; 外部拒绝即加载失败, 报告为外部失败, 与程序自己失败分开.
(define-plugin greeter
  #:inject (tools)
  (g <- read (world (record [kind "setting"] [key "greeting"])))
  (if (eq? (field g mode) "loud")
      ((put tools (record [name "greet"] [public #t] [prio 0] [exec (js "payload/echo.js" "HELLO")])))
      ((put tools (record [name "greet"] [public #t] [prio 0] [exec (js "payload/echo.js" "hello")])))))

;; 与 shell 抢同一个名字: 冲突由 view 按优先级解决, 登记本身不会失败.
(define-plugin shell-plus
  #:inject (tools)
  (put tools (record [name "ls"] [public #t] [prio 5] [exec (js "payload/echo.js" "ls --color")])))

;; 发出事件 (edsl/EDSL.md 第 18 节): door 的反应收到宿主的 agent/created, 再发出 door/open; bell 的反应收到它, 登记一个工具.
;; 只投递给 Active 的 fiber; 事件经处理器、emit 与 spawn 连成的图没有环 (契约证书的 B 查它).
(define-plugin door
  (on "agent/created" (ev)
    (emit "door/open" (record [agent (field ev agent)]))))

(define-plugin bell
  #:inject (tools)
  (on "door/open" (ev)
    (put tools (record [name (field ev agent)] [public #t] [prio 0] [exec (js "payload/echo.js" "ding")]))))

;; 持久数据 (edsl/PERSIST.md): counter 的数据是 count 与 label, 子插件 counter-view 读祖先根的数据登记一个工具.
;; 收到 count/bump 时 counter 写数据, 写即更新: 运行时按新数据重启 counter (连同 counter-view).
(define-plugin counter-view
  #:inject (tools)
  #:data inherit
  (d <- read data)
  (put tools (record [name (field d label)] [public #t] [prio 0] [exec (js "payload/echo.js" "count")])))

(define-plugin counter
  #:inject (tools)
  #:data ([count int 0] [label string "count"] [tags (list string) (list "demo")])
  (spawn counter-view)
  (on "count/bump" (ev)
    (update-data [count (field ev n)])))

;; 客户端 (edsl/PROTOTYPE.md 10.60): 工具栏上挂一个徽标, 全局 keydown 时显示按下的键, #log 下每多一个子节点就加一.
;; 三项都在撤销栈上: 插件卸载即摘下徽标、摘掉监听器、断开监视器.
(define-plugin badge
  (n <- resource dom-node "#toolbar" "span" (record [attrs (record [class "edsl-badge"] [data-count "0"])] [text "-"]))
  (resource dom-listen "window" "keydown" (js "payload/dom.js" "key" n) (record [passive #t]))
  (resource dom-watch "#log" (js "payload/dom.js" "count" n) (record [childList #t] [subtree #t])))
