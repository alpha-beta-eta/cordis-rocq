#lang s-exp "../lang.rkt"
;; 调用期的键读了两次
(define-plugin p
  #:host dsh
  #:late (llm)
  (l <- read llm)
  (m <- read llm)
  (resource "x.cjs" l m))
