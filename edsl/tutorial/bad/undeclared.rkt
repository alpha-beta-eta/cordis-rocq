#lang s-exp "../../racket/lang.rkt"
;; 教程第 7 节: 往没有声明的键 put, 展开期报错
(define-plugin hello
  (put tools (record [name "hello"] [exec (js "tutorial/payload/greet.js" "Hello")])))
