#lang s-exp "../lang.rkt"
;; dom-listen 的目标只能是 "window" 或 "document": 元素上的监听由载荷经节点句柄挂, 展开期报错
(define-plugin elsewhere
  (resource dom-listen "#toolbar" "click" (js "payload/dom.js" "key" 0)))
