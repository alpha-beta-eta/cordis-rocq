#lang s-exp "../lang.rkt"
;; 反例: 层目标由所有者持有, 总在场, 不能写进 #:optional
(define-plugin bad
  #:host lab
  #:optional (knob))
