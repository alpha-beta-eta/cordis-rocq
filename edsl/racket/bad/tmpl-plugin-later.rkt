#lang s-exp "../lang.rkt"
;; 顶层调用之后才定义的插件模板
(tp "x")
(define-plugin-template (tp n) #:name (tp- n) #:inject (tools) (put tools (record [name n])))
