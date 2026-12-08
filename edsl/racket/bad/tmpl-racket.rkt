#lang s-exp "../lang.rkt"
;; 模板体只能用这门语言写: Racket 的函数应用不是语句
(define-template (say n) (displayln n))
(define-plugin p
  #:inject (tools)
  (say "x"))
