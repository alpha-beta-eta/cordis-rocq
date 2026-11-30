#lang s-exp "../lang.rkt"
;; process 的选项只有 cwd 与 env: 想经 shell 解释命令行, 展开期报错
(define-plugin sh
  #:inject (tools)
  (resource process "ls" (list "-l") (record [shell #t])))
