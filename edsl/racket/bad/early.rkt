#lang s-exp "../lang.rkt"
;; 在 provide 之前就往自己的键里 put: 演算里这一步以 EUnresolved 失败 (theories/ProvCheck.v), 分析器拒绝
(define-plugin early
  #:provide (api)
  (put api (record [v 1]))
  (provide api (record [v 0])))
