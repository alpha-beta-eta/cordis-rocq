#lang s-exp "../lang.rkt"
;; 依赖块写在 loop 里 (实现范围, edsl/PARTS.md 2.5)
(define-plugin p
  #:inject (config)
  (c <- read config)
  (loop (n (field c names)) #:max 2
    (part q (resource "x.cjs" n))))
