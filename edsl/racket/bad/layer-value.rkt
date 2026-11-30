#lang s-exp "../lang.rkt"
;; 反例: 值层的值不在端口表的值域里
(define-plugin bad
  #:host lab
  #:inject (knob)
  (put knob (record [set "z"])))
