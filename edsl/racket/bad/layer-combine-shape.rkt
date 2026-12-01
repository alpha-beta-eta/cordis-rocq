#lang s-exp "../lang.rkt"
;; 反例: 组合层的一层只能取一种角色, 这里同时写了 args 与 result
(define-plugin bad
  #:host lab
  #:inject (mix)
  (put mix (record [args (js "payload/mix.js" "args" "A")] [result (js "payload/mix.js" "result" "A")])))
