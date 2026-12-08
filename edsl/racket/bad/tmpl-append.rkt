#lang s-exp "../lang.rkt"
;; 拼成的字面量只能由生成时的字面量拼: 运行时读到的值不行
(define-plugin p
  #:inject (config tools)
  (c <- read config)
  (put tools (record [name (literal-append "a" (field c x))])))
