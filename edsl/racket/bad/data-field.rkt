#lang s-exp "../lang.rkt"
;; 写没有声明的字段: 展开期报错
(define-plugin typo
  #:data ([count int 0])
  (on "bump" (ev) (update-data [cuont 1])))
