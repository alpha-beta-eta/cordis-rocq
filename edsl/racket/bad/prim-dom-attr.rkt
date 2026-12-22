#lang s-exp "../lang.rkt"
;; dom-node 的属性不能是行内处理器 (on*): 行为经载荷挂在节点句柄上, 展开期报错
(define-plugin inline
  (resource dom-node "#toolbar" "button" (record [attrs (record [onclick "alert(1)"])])))
