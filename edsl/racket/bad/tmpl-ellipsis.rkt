#lang s-exp "../lang.rkt"
;; 同一个 ... 里的语句块参数要一样长
(define-template (pairs (ks ...) (vs ...)) (put tools (record [ks vs] ...)))
(define-plugin p
  #:inject (tools)
  (pairs (a b) ("x")))
