#lang s-exp "../lang.rkt"
;; 块的全名 (外层/块名) 与另一个插件重名
(define-plugin p/q
  (resource "x.cjs"))
(define-plugin p
  (part q (resource "y.cjs")))
