#lang s-exp "../lang.rkt"
;; 读一个不能 read 的端口 (hostServices 只能 put): 展开期报错
(define-plugin peek
  #:host dsh
  #:inject (hostServices)
  (h <- read hostServices)
  (put hostServices (record [name "x"] [define (js "p.js" h)])))
