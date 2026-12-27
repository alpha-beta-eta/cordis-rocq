#lang s-exp "../lang.rkt"
;; 没有 #:data 而读数据: 展开期报错 (子插件要写 #:data inherit, 头部写明它依赖根的数据)
(define-plugin nodata
  #:inject (tools)
  (d <- read data)
  (put tools (record [name (field d label)] [public #t] [prio 0])))
