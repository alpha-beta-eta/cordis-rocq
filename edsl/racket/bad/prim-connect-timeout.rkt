#lang s-exp "../lang.rkt"
;; connect 的获取超时要是正整数毫秒: 0 在展开期报错
(define-plugin link
  #:inject (tools)
  (resource connect "ws://127.0.0.1:18644/" (record [timeout 0])))
