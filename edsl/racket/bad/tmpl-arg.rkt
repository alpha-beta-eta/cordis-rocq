#lang s-exp "../lang.rkt"
;; 模板不是值, 不能当实参传
(define-template (tool n) (put tools (record [name n])))
(define-template (twice t) (t "a") (t "b"))
(define-plugin p
  #:inject (tools)
  (twice tool))
