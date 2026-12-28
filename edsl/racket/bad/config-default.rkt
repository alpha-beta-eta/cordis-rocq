#lang s-exp "../lang.rkt"
;; 配置的默认值与类型不符: 展开期报错
(define-plugin wrong
  #:config ([port int "8080"])
  (c <- read config))
