#lang s-exp "../lang.rkt"
;; interval 要毫秒数与回调两个参数: 展开期报错
(define-plugin beat
  #:inject (tools)
  (resource interval (js "payload/tick.js" "beat")))
