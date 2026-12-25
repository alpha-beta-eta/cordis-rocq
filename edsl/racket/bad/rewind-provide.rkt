#lang s-exp "../lang.rkt"
;; #:rewind 的插件提供名字: 展开期报错 (rt.js 只回卷不提供的根 fiber, edsl/FREER.md 21)
(define-plugin host
  #:export (tools)
  #:rewind
  (provide tools (record [kind "tools"])))
