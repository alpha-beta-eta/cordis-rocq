#lang s-exp "../lang.rkt"
;; 在带作用域的子 fiber 之外读实例条目: 展开期报错 (这里没有所在的实例). 普通反应里也不行, 它不依赖任何条目
(define-plugin loose
  #:host dsh
  (on "agent/created" (x)
    (v <- read entry)
    (put restrict (record [deny (list "x")]))))
