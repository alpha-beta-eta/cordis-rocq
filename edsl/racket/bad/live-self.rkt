#lang s-exp "../lang.rkt"
;; #:live 地读整张工具表, 又往 tools 登记自己的工具: 分析器拒绝 (I3 不自反馈, edsl/REFERENCE.md 3.1)
(define-plugin self-lister
  #:inject (tools)
  (ts <- read (world (record [kind "tools"])) #:live)
  (put tools (record [name "self-lister"] [public #t] [prio 0] [exec (js "payload/echo.js" ts)])))
