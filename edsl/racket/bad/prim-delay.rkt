#lang s-exp "../lang.rkt"
;; 周期为 0 的 interval 是忙循环: 字面量在展开期检查
(define-plugin spin
  #:inject (tools)
  (resource interval 0 (js "payload/tick.js" "spin")))
