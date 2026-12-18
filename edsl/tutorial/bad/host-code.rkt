#lang s-exp "../../racket/lang.rkt"
;; 教程第 7 节: 想在宿主语言里检查操作的结果, 写不出来
(define-plugin greeter
  #:inject (tools)
  #:optional (settings)
  (s <- read? settings)
  (when (string=? (field s word) "Hi")
    (put tools (record [name "greet"] [exec (js "tutorial/payload/greet.js" "Hi")]))))
