#lang s-exp "../lang.rkt"
;; for-literal 只能对生成时的字面量表循环, 不能对运行时读到的值
(define-plugin p
  #:inject (config tools)
  (c <- read config)
  (for-literal ([n c]) (put tools (record [name n]))))
