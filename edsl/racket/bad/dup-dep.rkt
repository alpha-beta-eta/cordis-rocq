#lang s-exp "../lang.rkt"
;; 一个名字只能是一种依赖: 既写进 #:inject 又写进 #:local, 展开期报错
(define-plugin both
  #:inject (state)
  #:local (state)
  (s <- read state))
