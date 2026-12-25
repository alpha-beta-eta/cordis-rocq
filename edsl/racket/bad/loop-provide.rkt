#lang s-exp "../lang.rkt"
;; 循环里 provide: 零次的路径漏了 provide, 上界大于 1 时一条路径提供两次, 分析器拒绝 (edsl/FREER.md 24)
(define-plugin host
  #:inject (config)
  #:export (tools)
  (cfg <- read config)
  (loop (n (field cfg names)) #:max 2
    (provide tools (record [kind n]))))
