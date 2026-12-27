#lang s-exp "../lang.rkt"
;; 写了 try 而头部没有声明 #:freer: 展开期拒绝 (freer 形式只在 fork 线上跑, 头部要说出来, edsl/PRINCIPLES.md P8)
(define-plugin namer
  #:inject (tools)
  (try ((put tools (record [name "a"] [public #t] [exec (js "payload/echo.js" "a")])))
       (else (fail "x"))))
