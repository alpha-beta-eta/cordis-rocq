#lang s-exp "../lang.rkt"
;; 反例: outside 要是标记的列表, 这里写成了一个字符串
(define-plugin bad
  #:host lab
  #:inject (greet)
  (put greet (record [wrap (js "payload/greet.js" "K")] [outside "layer-hi"])))
