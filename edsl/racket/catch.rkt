#lang s-exp "lang.rkt"
;;; 局部 catch (edsl/EDSL.md 22). 同一组插件在 ../ocaml/catch_plugins.ml 中用 OCaml 版写了一遍, 两边生成的 AST 与 JS 应逐字相同.

(define-plugin tools-host
  #:export (tools)
  (provide tools (record [kind "tools"])))

(define-plugin config
  #:export (config)
  (provide config (record [enabled #f] [prefix "pet"])))

;; 按配置登记一个带前缀的工具; 配置关着时主体失败: 撤掉刚登记的那个, 改登记 plain.
;; try 之前登记的 base 留着, 之后的 tail 两条路都走.
(define-plugin namer
  #:inject (tools config)
  (put tools (record [name "base"] [public #t] [prio 0] [exec (js "payload/echo.js" "base")]))
  (cfg <- read config)
  (try ((put tools (record [name (field cfg prefix)] [public #t] [prio 1] [exec (js "payload/echo.js" (field cfg prefix))]))
        (when (not (field cfg enabled)) (fail "disabled")))
       (else (put tools (record [name "plain"] [public #t] [prio 1] [exec (js "payload/echo.js" "plain")]))))
  (put tools (record [name "tail"] [public #t] [prio 0] [exec (js "payload/echo.js" "tail")])))

;; 嵌套: 内层的 handler 也失败, 由外层接住, 撤到外层的 try 之前 (a、b 都撤掉), 只登记 c
(define-plugin nested
  #:inject (tools)
  (try ((put tools (record [name "a"] [public #t] [prio 0] [exec (js "payload/echo.js" "a")]))
        (try ((put tools (record [name "b"] [public #t] [prio 0] [exec (js "payload/echo.js" "b")]))
              (fail "b"))
             (else (fail "inner"))))
       (else (put tools (record [name "c"] [public #t] [prio 0] [exec (js "payload/echo.js" "c")])))))
