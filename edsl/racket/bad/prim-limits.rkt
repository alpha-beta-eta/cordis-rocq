#lang s-exp "../lang.rkt"
;; worker 的 limits 只有 resourceLimits 的四个字段: maxHeap 在展开期报错
(define-plugin pool
  #:inject (tools)
  (resource worker "payload/square.js" (record [limits (record [maxHeap 16])])))
