#lang s-exp "../lang.rkt"
;; 数据的类型只有 int、string、bool、(list string)、(list int): 嵌套记录展开期报错
(define-plugin nested
  #:data ([cfg (record int) 0])
  (on "bump" (ev) (update-data [cfg 1])))
