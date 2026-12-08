#lang s-exp "../lang.rkt"
;; 模板体调用之后才定义的模板 (互相递归的入口): 展开期报错
(define-template (first n) (second n))
(define-template (second n) (put tools (record [name n])))
(define-plugin p
  #:inject (tools)
  (first "x"))
