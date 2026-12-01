#lang s-exp "../lang.rkt"
;; 反例: 值层没有 sig 这个字段
(define-plugin bad
  #:host lab
  #:inject (knob)
  (put knob (record [set "a"] [sig (record [arity 1])])))
