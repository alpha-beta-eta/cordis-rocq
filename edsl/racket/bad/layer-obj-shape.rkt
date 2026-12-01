#lang s-exp "../lang.rkt"
;; 反例: 成员 mix 的一层同时写了两种角色, 按成员自己的端口检查即被拒
(define-plugin bad
  #:host lab
  #:inject (obj)
  (put obj (record [methods (record [mix (record [args (js "payload/mix.js" "args" "A")] [result (js "payload/mix.js" "result" "A")])])])))
