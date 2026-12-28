#lang s-exp "../lang.rkt"
;; 配置的类型与 #:data 相同, 没有记录: 展开期报错
(define-plugin nested
  #:config ([server (record int)])
  (c <- read config))
