#lang s-exp "../lang.rkt"
;; 同一个插件里两个块同名 (嵌套的也算)
(define-plugin p
  (part q
    (resource "x.cjs")
    (part q (resource "y.cjs"))))
