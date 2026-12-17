#lang s-exp "../lang.rkt"
;; 默认值与类型不符: 展开期报错
(define-plugin wrong
  #:data ([count int "zero"])
  (on "bump" (ev) (update-data [count 1])))
