#lang s-exp "../lang.rkt"
;; 两次调用拼出同一个插件名: 同一个名字定义了两次
(define-plugin-template (tp n) #:name (tp- n) #:inject (tools) (put tools (record [name n])))
(tp "x")
(for-literal ([n ("y" "x")]) (tp n))
