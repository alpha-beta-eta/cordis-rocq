#lang s-exp "../lang.rkt"
;; 反例: 值层目标收到包装层的形状
(define-plugin bad
  #:host lab
  #:inject (knob)
  (put knob (record [wrap (js "payload/greet.js" "A")])))
