#lang s-exp "../lang.rkt"
;; 调用期引用进了条件: 加载的走法会取决于服务来得早晚 (edsl/PARTS.md 3.1)
(define-plugin p
  #:host dsh
  #:late (llm)
  (l <- read llm)
  (when (present? l) (resource "x.cjs")))
