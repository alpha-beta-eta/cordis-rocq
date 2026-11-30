#lang s-exp "../lang.rkt"
;; watch 的 recursive 要是布尔: 字符串在展开期报错
(define-plugin deep
  #:inject (tools)
  (resource watch "/tmp/x" (js "payload/seen.js" "d") (record [recursive "yes"])))
