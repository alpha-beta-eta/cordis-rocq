#lang s-exp "../lang.rkt"
;; 块里用了外层从宿主端口读到的服务: 要在块里声明依赖再读 (edsl/PARTS.md 2.3)
(define-plugin p
  #:host dsh
  #:inject (connection)
  (c <- read connection)
  (part web
    #:inject (webServer)
    (resource "x.cjs" c)))
