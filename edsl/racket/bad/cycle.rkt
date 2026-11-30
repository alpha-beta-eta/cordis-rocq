#lang s-exp "../lang.rkt"
;; 依赖成环: 链接期报错. 名字的边只从导出者出发, 所以环要经导出名.
(define-plugin a #:inject (y) #:export (x) (provide x (record)))
(define-plugin b #:inject (x) #:export (y) (provide y (record)))
