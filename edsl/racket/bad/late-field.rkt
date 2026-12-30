#lang s-exp "../lang.rkt"
;; 对调用期引用取字段: 服务只有载荷在调用时取得到
(define-plugin p
  #:host dsh
  #:late (llm)
  (l <- read llm)
  (resource "x.cjs" (field l listModels)))
