#lang s-exp "../lang.rkt"
;; 反例: 包装层的 wrap 是字面量, 不是载荷闭包
(define-plugin bad
  #:host lab
  #:inject (greet)
  (put greet (record [wrap "x"])))
