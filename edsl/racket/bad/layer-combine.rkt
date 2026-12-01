#lang s-exp "../lang.rkt"
;; 反例: 组合层的认领函数是字面量, 不是载荷闭包
(define-plugin bad
  #:host lab
  #:inject (mix)
  (put mix (record [claim #t] [run (js "payload/mix.js" "run" "B")])))
