#lang s-exp "../lang.rkt"
;; 没有 #:config 也没有名叫 config 的键就读配置: 展开期报错
(define-plugin undeclared
  (c <- read config))
