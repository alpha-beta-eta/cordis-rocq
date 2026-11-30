#lang s-exp "../lang.rkt"
;; 端口由宿主提供, 不能写进 #:export: 展开期报错
(define-plugin mine
  #:host dsh
  #:export (tools)
  (provide tools (record)))
