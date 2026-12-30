#lang s-exp "../lang.rkt"
;; 依赖块写在反应里: 捕获要 provide, 反应里不能提供键 (I2)
(define-plugin p
  #:inject (config)
  (c <- read config)
  (on "x" (ev)
    (part q (resource "x.cjs" c))))
