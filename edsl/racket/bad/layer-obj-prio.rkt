#lang s-exp "../lang.rkt"
;; 反例: 对象目标的成员不能带 prio, 优先级是整个对象的
(define-plugin bad
  #:host lab
  #:inject (obj)
  (put obj (record [methods (record [greet (record [wrap (js "payload/greet.js" "J")] [prio 1])])])))
