#lang s-exp "../lang.rkt"
;; 语句模板只能写在插件体里语句的位置, 不能写在模块顶层
(define-template (tool n) (put tools (record [name n])))
(tool "x")
