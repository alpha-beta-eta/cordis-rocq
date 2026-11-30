#lang s-exp "../lang.rkt"
;; 贡献键: prio 要是非负整数, public 要是布尔: 展开期报错
(define-plugin sloppy
  #:inject (tools)
  (put tools (record [name "ls"] [public "yes"])))
