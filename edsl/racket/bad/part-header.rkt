#lang s-exp "../lang.rkt"
;; 块的头部只有 #:inject 与 #:optional
(define-plugin p
  (part q
    #:provide (api)
    (provide api (record))))
