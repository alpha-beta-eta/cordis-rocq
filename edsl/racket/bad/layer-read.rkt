#lang s-exp "../lang.rkt"
;; 反例: 启动程序不读层目标的实际值 (读它就是对贡献键的 Read, 与别人的层不可交换, LAYERS.md 第 4 节)
(define-plugin bad
  #:host lab
  #:inject (knob)
  (v <- read knob))
