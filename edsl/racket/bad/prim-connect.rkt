#lang s-exp "../lang.rkt"
;; connect 只连 WebSocket: http:// 的 URL 在展开期报错
(define-plugin link
  #:inject (tools)
  (resource connect "http://127.0.0.1:18644/"))
