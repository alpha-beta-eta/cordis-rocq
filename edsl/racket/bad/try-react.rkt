#lang s-exp "../lang.rkt"
;; 反应里写了 try: 分析器拒绝 (反应跑在子 fiber 上, 失败不会被接住, edsl/FREER.md 22)
(define-plugin watcher #:freer
  #:inject (tools)
  (on "agent/created" (ev)
    (try ((put tools (record [restrict (field ev agent)] [deny "rm"])) (fail "x"))
         (else (put tools (record [restrict (field ev agent)] [deny "ls"]))))))
