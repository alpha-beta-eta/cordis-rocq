#lang s-exp "../lang.rkt"
;; 块依赖的导出名外层没有声明: 链接期的 kSub 拒绝 (edsl/PARTS.md 第 5 节)
(define-plugin host
  #:export (api)
  (provide api (record [v 1])))
(define-plugin p
  (part q
    #:inject (api)
    (a <- read api)
    (resource "x.cjs" a)))
