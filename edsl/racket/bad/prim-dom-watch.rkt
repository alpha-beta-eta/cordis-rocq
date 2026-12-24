#lang s-exp "../lang.rkt"
;; dom-watch 的选项是布尔, 字段只有 childList、attributes、characterData、subtree: 展开期报错
(define-plugin sloppy
  (resource dom-watch "#log" (js "payload/dom.js" "count" 0) (record [subtree "yes"])))
