#lang s-exp "../lang.rkt"
;; listen 的端口要在 0..65535: 展开期报错
(define-plugin web
  #:inject (tools)
  (resource listen 70000 (js "payload/hello.js" "hi")))
