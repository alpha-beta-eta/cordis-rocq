#lang s-exp "../lang.rkt"
;; 提供名字的插件写了 try: 分析器拒绝 (rt.js 只在不提供的根 fiber 上接住失败, edsl/FREER.md 22)
(define-plugin host #:freer
  #:export (tools)
  (provide tools (record [kind "tools"]))
  (try ((fail "x")) (else)))
