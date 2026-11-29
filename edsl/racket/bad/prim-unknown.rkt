#lang s-exp "../lang.rkt"
;; 以名字写的 resource 是运行时的原语, 没有叫 cron 的原语: 展开期报错
(define-plugin cron
  #:inject (tools)
  (resource cron "0 * * * *" (js "payload/tick.js" "hourly")))
