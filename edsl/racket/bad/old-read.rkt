#lang s-exp "../lang.rkt"
;; 2026-12-27 以前的读形式 read?: 展开期拒绝并给出新写法 (x <- read k) (edsl/PRINCIPLES.md P2)
(define-plugin reader
  #:optional (config)
  (c <- read? config)
  (fail "x"))
