#lang s-exp "../lang.rkt"
;; 调用期引用只能交给载荷, 不能 provide
(define-plugin p
  #:host dsh
  #:late (llm)
  #:provide (api)
  (l <- read llm)
  (provide api (record [llm l])))
