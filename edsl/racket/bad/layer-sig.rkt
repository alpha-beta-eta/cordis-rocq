#lang s-exp "../lang.rkt"
;; 反例: 层要求 greet 收 2 个参数, 端口表里 greet 的 sig 是 arity 1
(define-plugin bad
  #:host lab
  #:inject (greet)
  (put greet (record [wrap (js "payload/greet.js" "S")] [sig (record [arity 2])])))
