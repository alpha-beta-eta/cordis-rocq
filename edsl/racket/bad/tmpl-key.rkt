#lang s-exp "../lang.rkt"
;; 模板展开出未声明的键: 照常报错, 位置在模板体, 消息附上展开栈
(define-template (tool n) (put agents (record [name n])))
(define-plugin p
  #:inject (tools)
  (tool "x"))
