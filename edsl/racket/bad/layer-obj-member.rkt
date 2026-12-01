#lang s-exp "../lang.rkt"
;; 反例: knob 不是对象目标 obj 的成员
(define-plugin bad
  #:host lab
  #:inject (obj)
  (put obj (record [methods (record [knob (record [set "a"])])])))
