#lang s-exp "../lang.rkt"
;; 挂进作用域实例上下文的子插件 (mount) 是那个上下文的插件, 祖先的私有提供不在那里: 它的 #:local 解析不了,
;; 链接期报错 (普通 spawn 进来就可以)
(define-plugin child
  #:host dsh
  #:local (secret)
  (s <- read secret))
(define-plugin parent
  #:host dsh
  #:provide (secret)
  (provide secret (record [v 1]))
  (each agent (a)
    (mount child)))
