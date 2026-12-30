#lang s-exp "../lang.rkt"
;; 依赖块 part (edsl/PARTS.md 第 2 节) 的正例. 输出要与 hand.rkt 手写的展开逐字相同 (check.sh 比较两者).
(define-plugin p
  #:host dsh
  #:inject (agents config events)
  #:optional (sessions)
  #:provide (api)
  (a <- read agents)
  (cfg <- read config)
  (e <- resource "x.cjs" (record [agents a]))
  (provide api (record [engine e]))
  ;; 捕获句柄; 同一个变量用两次只有一个字段
  (part tool
    #:inject (tools)
    (put tools (record [name "t"] [description "d"] [parameters (record)] [output (record [schema (record)] [render (js "p.cjs" "r" e)])]
                       [execute (js "p.cjs" "x" e)])))
  ;; 什么都不捕获: 没有环境键
  (part plain
    #:inject (commands)
    (put commands (record [name "c"] [description "d"] [handler (js "p.cjs" "h")])))
  ;; 写在分支里: 没走到的路径上补空的环境; 块里可以有反应
  (if (field cfg web)
      ((part web
         #:inject (webServer)
         #:optional (sessions)
         (s <- read sessions)
         (h <- resource "y.cjs" e s)
         (put webServer (record [kind "exact"] [path "/p"] [handler (js "p.cjs" "route" h)]))
         (on "x/y" (ev) (resource "z.cjs" ev e cfg))))
      ((when (field cfg other)
         (part other (resource "o.cjs" (field cfg other))))))
  ;; 嵌套: 里层用到最外层的 e 与中间层的 h, e 经中间的块逐层传下去
  (part mid
    #:inject (webServer)
    (h <- resource "m.cjs")
    (part inner
      #:optional (webServer)
      (w <- read webServer)
      (when (present? w)
        (resource "i.cjs" e h w))))
  (put events (record [event "x"] [handler (js "p.cjs" "l" e)])))
