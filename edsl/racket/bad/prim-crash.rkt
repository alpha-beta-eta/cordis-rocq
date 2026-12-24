#lang s-exp "../lang.rkt"
;; crash 要是布尔: 写成字符串在展开期报错
(define-plugin daemon
  #:inject (tools)
  (resource process "node" (list "-e" "0") (record [crash "yes"])))
