#lang s-exp "../lang.rkt"
;; 写了 #:config 又有名叫 config 的键: (read config) 说不清读哪个, 展开期报错
(define-plugin both
  #:inject (config)
  #:config ([port int 8080])
  (c <- read config))
