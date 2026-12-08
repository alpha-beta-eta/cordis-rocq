#lang s-exp "../lang.rkt"
;; 实参个数与参数不同
(define-template (tool n k) (put tools (record [name n] [k k])))
(define-plugin p
  #:inject (tools)
  (tool "x"))
