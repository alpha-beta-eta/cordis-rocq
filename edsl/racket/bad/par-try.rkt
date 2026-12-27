#lang s-exp "../lang.rkt"
;; par 的分支里写了 try: 分析器拒绝 (撤到选择点会连别的分支的效应一起撤, rt.js 当作程序失败, edsl/FREER.md 25)
(define-plugin racer #:freer
  #:inject (tools)
  (par ((try ((fail "x")) (else)))
       ((put tools (record [name "b"] [public #t] [prio 0] [exec (js "payload/echo.js" "b")])))))
