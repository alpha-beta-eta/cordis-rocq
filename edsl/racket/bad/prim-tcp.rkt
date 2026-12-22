#lang s-exp "../lang.rkt"
;; tcp 同 listen: 选项只有 host, backlog 在展开期报错
(define-plugin echo
  #:inject (tools)
  (resource tcp 0 (js "payload/echo-tcp.js" "echo") (record [backlog 16])))
