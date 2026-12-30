#lang s-exp "../lang.rkt"
;; #:late 只能写宿主端口 (edsl/PARTS.md 第 5 节)
(define-plugin p
  #:host dsh
  #:late (mykey)
  (l <- read mykey)
  (resource "x.cjs" l))
