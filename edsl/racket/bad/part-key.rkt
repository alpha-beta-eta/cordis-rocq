#lang s-exp "../lang.rkt"
;; 块里读了外层声明而自己没有声明的键: 依赖是块自己的
(define-plugin p
  #:inject (settings)
  (part q
    (c <- read settings)
    (resource "x.cjs" c)))
