#lang s-exp "../../racket/lang.rkt"
;; 教程第 7 节: 依赖成环, 链接期拒绝
(define-plugin clock
  #:inject (calendar)
  #:export (clock)
  (provide clock (record)))

(define-plugin calendar
  #:inject (clock)
  #:export (calendar)
  (provide calendar (record)))
