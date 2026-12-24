#lang s-exp "../lang.rkt"
;; 在带作用域的子 fiber 之外挂子插件: 展开期报错 (这里没有所在的作用域实例, 不知道挂进谁的上下文). 普通反应里也不行
(define-plugin inner
  #:host dsh
  #:inject (webServer)
  (put webServer (record [path "/x"] [handler (js "x.cjs" "route")])))

(define-plugin loose
  #:host dsh
  (on "agent/created" (x)
    (mount inner)))
