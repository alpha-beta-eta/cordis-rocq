#lang s-exp "../lang.rkt"
;; 调用期读取 #:late (edsl/PARTS.md 第 3 节) 的小例子. 输出要与 late-hand.rkt 手写的展开逐字相同 (check.sh), 运行时的检查在
;; test/late.js 与 test/late.mjs. 引用交给载荷 payload/late.cjs 记下, 测试从那里取.
(define-plugin caller
  #:host dsh
  #:inject (config)
  #:late (llm commands)
  (cfg <- read config)
  (l <- read llm)
  (c <- read commands)
  ;; 获取时就去取: 一律取不到
  (e <- resource "payload/late.cjs" "outer" (record [llm l] [commands (list c)]))
  ;; 块捕获引用: 用的是归这一块的视图
  (part tool
    #:inject (tools)
    (h <- resource "payload/late.cjs" "tool" (record [llm l]) e)
    (put tools (record [name "t"] [description "d"] [parameters (record)] [output (record [schema (record)] [render (js "payload/latecall.js")])]
                       [execute (js "payload/latecall.js" l h)])))
  ;; 块自己的 #:late
  (part own
    #:late (llm)
    (m <- read llm)
    (resource "payload/late.cjs" "own" (record [llm m]))))
