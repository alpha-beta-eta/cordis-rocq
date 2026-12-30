#lang s-exp "../lang.rkt"
;; 调用期的键在处理器里读: 要在启动程序里读, 处理器里用引用
(define-plugin p
  #:host dsh
  #:late (llm)
  (on "x" (ev)
    (l <- read llm)
    (resource "x.cjs" ev l)))
