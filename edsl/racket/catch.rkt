#lang s-exp "lang.rkt"
;;; 局部 catch (edsl/FREER.md 22)、有界循环 (第 24 节)、fiber 内的并发 (第 25 节) 与加载中途等待 (第 26 节). 同一组插件在 ../ocaml/catch_plugins.ml 中用 OCaml 版写了一遍, 两边生成的 AST 与 JS 应逐字相同.

(define-plugin tools-host
  #:export (tools)
  (provide tools (record [kind "tools"])))

(define-plugin config
  #:export (config)
  (provide config (record [enabled #f] [prefix "pet"] [names (list "ls" "cat")])))

;; 按配置登记一个带前缀的工具; 配置关着时主体失败: 撤掉刚登记的那个, 改登记 plain.
;; try 之前登记的 base 留着, 之后的 tail 两条路都走.
(define-plugin namer #:freer
  #:inject (tools config)
  (put tools (record [name "base"] [public #t] [prio 0] [exec (js "payload/echo.js" "base")]))
  (cfg <- read config)
  (try ((put tools (record [name (field cfg prefix)] [public #t] [prio 1] [exec (js "payload/echo.js" (field cfg prefix))]))
        (when (not (field cfg enabled)) (fail "disabled")))
       (else (put tools (record [name "plain"] [public #t] [prio 1] [exec (js "payload/echo.js" "plain")]))))
  (put tools (record [name "tail"] [public #t] [prio 0] [exec (js "payload/echo.js" "tail")])))

;; 嵌套: 内层的 handler 也失败, 由外层接住, 撤到外层的 try 之前 (a、b 都撤掉), 只登记 c
(define-plugin nested #:freer
  #:inject (tools)
  (try ((put tools (record [name "a"] [public #t] [prio 0] [exec (js "payload/echo.js" "a")]))
        (try ((put tools (record [name "b"] [public #t] [prio 0] [exec (js "payload/echo.js" "b")]))
              (fail "b"))
             (else (fail "inner"))))
       (else (put tools (record [name "c"] [public #t] [prio 0] [exec (js "payload/echo.js" "c")])))))

;; 有界循环: 对配置里的每个名字登记一个工具, 至多 4 个; 名字多于 4 个或不是列表时加载失败. 失败由 try 接住, 改登记 none
(define-plugin lister #:freer
  #:inject (tools config)
  (cfg <- read config)
  (try ((loop (n (field cfg names)) #:max 4
          (put tools (record [name n] [public #t] [prio 0] [exec (js "payload/echo.js" n)]))))
       (else (put tools (record [name "none"] [public #t] [prio 0] [exec (js "payload/echo.js" "none")]))))
  (put tools (record [name "listed"] [public #t] [prio 0] [exec (js "payload/echo.js" "listed")])))

;; 不带 try 的循环生成生成器形式 (for ... of); 名字太多时整个加载失败
(define-plugin plain-lister
  #:inject (tools config)
  (cfg <- read config)
  (loop (n (field cfg names)) #:max 4
    (when (not (eq? n "cat"))
      (put tools (record [name "plain-x"] [public #f] [prio 0] [exec (js "payload/echo.js" n)]))))
  (put tools (record [name "plain-done"] [public #t] [prio 0] [exec (js "payload/echo.js" "plain-done")])))
;; 并发: 两个分支各问一次外部世界, 一个在等回答时另一个照走; 两个都登记完再登记 gathered.
;; 外部拒绝 (外部失败) 不被接住, 整个加载失败
(define-plugin gatherer #:freer
  #:inject (tools)
  (par ((a <- read (world (record [ask "left"])))
        (put tools (record [name "left"] [public #t] [prio 0] [exec (js "payload/echo.js" a)])))
       ((b <- read (world (record [ask "right"])))
        (put tools (record [name "right"] [public #t] [prio 0] [exec (js "payload/echo.js" b)]))))
  (put tools (record [name "gathered"] [public #t] [prio 0] [exec (js "payload/echo.js" "gathered")])))
;; 提供者里的并发: 两个分支照样交错; 都走完才提供 api (freer 程序的提供在走完时生效)
(define-plugin par-provider #:freer
  #:inject (tools)
  #:export (api)
  (par ((a <- read (world (record [ask "p-left"])))
        (put tools (record [name "p-left"] [public #t] [prio 0] [exec (js "payload/echo.js" a)])))
       ((b <- read (world (record [ask "p-right"])))
        (put tools (record [name "p-right"] [public #t] [prio 0] [exec (js "payload/echo.js" b)]))))
  (provide api (record [kind "api"])))
;; 反应里的并发: 每个 agent 出现时, 两个分支各登记一条限制
(define-plugin par-reactor #:freer
  #:inject (tools)
  (on "agent/created" (ev)
    (par ((put tools (record [restrict (field ev agent)] [deny "rm"])))
         ((put tools (record [restrict (field ev agent)] [deny "ls"]))))))
;; 加载中途等待: 先登记 early, 再等可选的 config; config 还没有时停在这里 (不挡别的插件开始),
;; 出现后就地续上 (early 不撤), 按它的前缀登记
(define-plugin late-namer #:freer
  #:inject (tools)
  #:optional (config)
  (put tools (record [name "early"] [public #t] [prio 0] [exec (js "payload/echo.js" "early")]))
  (cfg <- read config #:wait)
  (put tools (record [name (field cfg prefix)] [public #t] [prio 0] [exec (js "payload/echo.js" (field cfg prefix))])))
;; 提供者里的 try (Ext/Catch.v 2026-12-27 起演算允许, rt.js 与 fork 都接): 配置关着时主体失败, 撤掉 tp-body 改登记 tp-plain;
;; 走完才提供 x
(define-plugin try-provider #:freer
  #:inject (tools config)
  #:export (x)
  (cfg <- read config)
  (try ((put tools (record [name "tp-body"] [public #t] [prio 0] [exec (js "payload/echo.js" "tp-body")]))
        (when (not (field cfg enabled)) (fail "disabled")))
       (else (put tools (record [name "tp-plain"] [public #t] [prio 0] [exec (js "payload/echo.js" "tp-plain")]))))
  (provide x (record [kind "x"])))
;; 反应里的 try: 反应子 fiber 自己接住. 每个 agent 出现时主体失败, 撤掉 rm 那条, 改登记 ls
(define-plugin try-reactor #:freer
  #:inject (tools)
  (on "agent/created" (ev)
    (try ((put tools (record [restrict (field ev agent)] [deny "rm"])) (fail "x"))
         (else (put tools (record [restrict (field ev agent)] [deny "ls"]))))))
