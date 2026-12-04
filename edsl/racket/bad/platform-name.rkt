#lang s-exp "../lang.rkt"
;; 平台名只能是 linux、win32、darwin: 展开期报错
(define-plugin only-windows
  #:platform (windows)
  (spawn only-windows))
