#lang s-exp "../lang.rkt"
;; 插件模板只能写在模块顶层, 不能写在插件体里
(define-plugin-template (tp n) #:name (tp- n) #:inject (tools) (put tools (record [name n])))
(define-plugin p
  #:inject (tools)
  (tp "x"))
