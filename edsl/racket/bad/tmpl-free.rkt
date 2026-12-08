#lang s-exp "../lang.rkt"
;; 卫生: 模板体里的变量要是参数, 不会抓到调用处的同名变量
(define-template (tool) (put tools (record [name "x"] [run (js "x.js" "run" c)])))
(define-plugin p
  #:inject (config tools)
  (c <- read config)
  (tool))
