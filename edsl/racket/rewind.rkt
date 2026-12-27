#lang s-exp "lang.rkt"
;;; 局部回卷 (edsl/FREER.md 21). 同一组插件在 ../ocaml/rewind_plugins.ml 中用 OCaml 版写了一遍, 两边生成的 AST 与 JS 应逐字相同.

(define-plugin tools-host
  #:export (tools)
  (provide tools (record [kind "tools"])))

(define-plugin config
  #:export (config)
  (provide config (record [enabled #t] [prefix "pet"])))

;; config 换了提供者时: 撤掉反应的登记、按配置的贡献与对 config 的读, 留下 tag, 从读 config 处续上.
;; 读入栈 (rt.js 的 freer 插件), 所以按读到的值做的 put 也跟着撤掉, 不会留下旧配置的贡献.
(define-plugin tagger
  #:inject (tools config)
  #:rewind
  (put tools (record [name "tag"] [public #t] [prio 0] [exec (js "payload/echo.js" "tag")]))
  (cfg <- read config)
  (when (field cfg enabled)
    (put tools (record [name (field cfg prefix)] [public #t] [prio 1] [exec (js "payload/echo.js" (field cfg prefix))])))
  (on "agent/created" (ev)
    (put tools (record [restrict (field ev agent)] [deny "rm"])))
  (put tools (record [name "tagged"] [public #t] [prio 0] [exec (js "payload/echo.js" "tagged")])))

;; 提供东西的回卷插件 (Ext/Rewind.v 2026-12-27 起, rt.js 与 fork 都回卷): config 换了提供者时撤到读 config 之前.
;; 回卷不留提供 x: 先等依赖者 x-user 卸载, 才撤 xm-done 与 x; xm 留着. 从读 config 处续上, 再提供 x, x-user 重新加载
(define-plugin x-maker
  #:inject (tools config)
  #:export (x)
  #:rewind
  (put tools (record [name "xm"] [public #t] [prio 0] [exec (js "payload/echo.js" "xm")]))
  (cfg <- read config)
  (provide x (record [kind (field cfg prefix)]))
  (put tools (record [name "xm-done"] [public #t] [prio 0] [exec (js "payload/echo.js" "xm-done")])))

(define-plugin x-user
  #:inject (tools x)
  (xv <- read x)
  (put tools (record [name "xu"] [public #t] [prio 0] [exec (js "payload/echo.js" (field xv kind))])))

;; spawn 过的回卷插件 (Ext/Rewind.v 2026-12-27 的 es_retire, rt.js 与 fork 都回卷): config 换了提供者时撤到读 config 之前.
;; 回卷不留子 fiber: 先处置 s-kid、等它移除, 才撤 spawn 项; sm 留着. 从读 config 处续上, 再 spawn s-kid
(define-plugin s-kid
  #:inject (tools)
  (put tools (record [name "sk"] [public #t] [prio 0] [exec (js "payload/echo.js" "sk")])))

(define-plugin s-maker
  #:inject (tools config)
  #:rewind
  (put tools (record [name "sm"] [public #t] [prio 0] [exec (js "payload/echo.js" "sm")]))
  (cfg <- read config)
  (spawn s-kid)
  (put tools (record [name "sm-done"] [public #t] [prio 0] [exec (js "payload/echo.js" (field cfg prefix))])))
