#lang s-exp "../lang.rkt"
;; kSub: 子插件依赖的导出名父插件也要声明 (子 fiber 继承父 fiber 的选择); 父插件没声明 tools, 链接期报错
(define-plugin child
  #:inject (tools)
  (put tools (record [name "x"])))
(define-plugin parent
  (spawn child))
