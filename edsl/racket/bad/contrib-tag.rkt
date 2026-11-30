#lang s-exp "../lang.rkt"
;; 贡献键: 标记由运行时按贡献者填, 程序不能写 tag (宿主侧的 H3): 展开期报错
(define-plugin forger
  #:inject (tools)
  (put tools (record [name "ls"] [tag "tools-host"])))
