#lang s-exp "../lang.rkt"
;; 提供名字的插件写了 par: 分析器拒绝 (rt.js 只在不提供的根 fiber 上交错, edsl/FREER.md 25)
(define-plugin host
  #:export (tools)
  (provide tools (record [kind "tools"]))
  (par ((fail "x")) ()))
