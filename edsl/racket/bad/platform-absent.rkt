#lang s-exp "../lang.rkt"
;; spawn 了这个平台上没有生成的插件 (按 linux 生成, 子插件只在 win32 上): 链接期报错
(define-plugin win-child
  #:platform (win32))
(define-plugin parent
  (spawn win-child))
