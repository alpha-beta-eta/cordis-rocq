#lang s-exp "../lang.rkt"
;; 同一个键既是依赖又是调用期读取
(define-plugin p
  #:host dsh
  #:inject (llm)
  #:late (llm)
  (l <- read llm)
  (resource "x.cjs" l))
