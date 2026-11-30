#lang s-exp "../lang.rkt"
;; worker 的选项只有 data: resourceLimits 在展开期报错
(define-plugin pool
  #:inject (tools)
  (resource worker "payload/square.js" (record [resourceLimits (record [maxOldGenerationSizeMb 16])])))
