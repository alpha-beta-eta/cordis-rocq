#lang s-exp "../lang.rkt"
;; 插件名的片段要是生成时的字面量 (名字、字符串、整数)
(define-plugin-template (tp n) #:name (tp- n) #:inject (tools) (put tools (record [name "x"])))
(tp (field c a))
