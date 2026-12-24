#lang s-exp "../lang.rkt"
;; connect 的 reconnect 次数要是正整数: 0 在展开期报错
(define-plugin link
  #:inject (tools)
  (resource connect "ws://127.0.0.1:18644/edsl" (record [reconnect (record [tries 0])])))
