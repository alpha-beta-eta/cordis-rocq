#lang s-exp "../lang.rkt"
;; case-literal 只能按字面量选, 不能按运行时读到的值
(define-template (pick v) (case-literal v [("a") (put tools (record [name "a"]))] [else (fail "no")]))
(define-plugin p
  #:inject (config tools)
  (c <- read config)
  (pick (field c mode)))
