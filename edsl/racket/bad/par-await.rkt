#lang s-exp "../lang.rkt"
;; par 的分支里写了 await: 分析器拒绝 (分支停下等键时别的分支的效应没法单独撤回, edsl/FREER.md 26)
(define-plugin racer #:freer
  #:inject (tools)
  #:optional (config)
  (par ((cfg <- read config #:wait))
       ((put tools (record [name "b"] [public #t] [prio 0] [exec (js "payload/echo.js" "b")])))))
