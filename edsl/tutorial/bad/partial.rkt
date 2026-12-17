#lang s-exp "../../racket/lang.rkt"
;; 教程第 7 节: 只在一个分支里 provide, 分析器拒绝
(define-plugin settings
  #:optional (defaults)
  #:export (settings)
  (d <- read? defaults)
  (when (present? d)
    (provide settings (record [word (field d word)]))))
