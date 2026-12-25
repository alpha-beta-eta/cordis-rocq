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
