#lang s-exp "../lang.rkt"
;; 模板调用自己: 不许递归, 展开期报错
(define-template (again n) (put tools (record [name n])) (again n))
(define-plugin p
  #:inject (tools)
  (again "x"))
