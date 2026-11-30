#lang s-exp "../lang.rkt"
;; calls 不要参数: 作用域不是按名字或配置区分的, 展开期报错
(define-plugin runner
  #:inject (tools)
  (c <- resource calls "tools")
  (put tools (record [name "run"] [exec (js "payload/run.js" c)])))
