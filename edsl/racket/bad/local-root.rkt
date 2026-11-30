#lang s-exp "../lang.rkt"
;; 私有依赖要有祖先私有地提供: 这个插件没有被谁 spawn, 它的 #:local 永远解析不了, 链接期报错
(define-plugin orphan
  #:local (secret)
  (s <- read secret))
