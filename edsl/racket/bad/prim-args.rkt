#lang s-exp "../lang.rkt"
;; process 的参数要是字符串: 数字字面量在展开期报错
(define-plugin sleeper
  #:inject (tools)
  (resource process "sleep" (list 10)))
