#lang s-exp "../lang.rkt"
;; watch 的选项只有 recursive: 想改成轮询 (fs.watchFile 的 interval), 展开期报错
(define-plugin poller
  #:inject (tools)
  (resource watch "/tmp/x" (js "payload/seen.js" "p") (record [interval 1000])))
