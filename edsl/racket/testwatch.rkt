#lang s-exp "lang.rkt"
;;; 测试看守: 从零写的 dsh 插件 (不是改写). 监视一个目录, 文件改动后自动跑测试命令, 给 agent 查询最近结果的工具,
;;; 有 webServer 时另有一个状态页. 载荷与安装方法在 ../dsh/testwatch/. 只有 Racket 版.
;;; 命令只从条目配置读, 工具改不了它: 否则 agent 能借它绕过宿主的审批运行任意命令.

(define-plugin testwatch-tools
  #:host dsh
  #:inject (tools events)
  #:local (runner)
  #:data inherit
  (r <- read runner)
  (d <- read data)
  (ev <- read events)
  (put tools (record [name "testwatch_status"]
                     [description "Show the latest result of the watched test command: passed or failed, the files that triggered it, and the end of its output. Does not run anything."]
                     [parameters (record [type "object"] [properties (record)])]
                     [output (record [schema (record [type "string"])] [render (js "dsh/testwatch/payload.cjs" "render")])]
                     [execute (js "dsh/testwatch/payload.cjs" "status" (field r state) (field d paused))]))
  (put tools (record [name "testwatch_run"]
                     [description "Run the configured test command now, wait for it to finish, and show the result."]
                     [parameters (record [type "object"] [properties (record)])]
                     [output (record [schema (record [type "string"])] [render (js "dsh/testwatch/payload.cjs" "render")])]
                     [execute (js "dsh/testwatch/payload.cjs" "run" (field r state) (field d paused))]))
  (put tools (record [name "testwatch_pause"]
                     [description "Pause or resume running the tests automatically on file changes. The choice survives restarts. The latest result is cleared."]
                     [parameters (record [type "object"]
                                         [properties (record [paused (record [type "boolean"])])]
                                         [required (list "paused")])]
                     [output (record [schema (record [type "string"])] [render (js "dsh/testwatch/payload.cjs" "render")])]
                     [execute (js "dsh/testwatch/payload.cjs" "pause" ev)])))

;; webServer 不在时这个子 fiber 等着, 别的照常; 所以不必写可选依赖, 它来去也不丢最近的结果
(define-plugin testwatch-page
  #:host dsh
  #:inject (webServer)
  #:local (runner)
  #:data inherit
  (r <- read runner)
  (d <- read data)
  (put webServer (record [kind "exact"] [path "/testwatch"]
                         [handler (js "dsh/testwatch/payload.cjs" "page" (field r state) (field d paused))])))

(define-plugin testwatch
  #:host dsh
  #:provide (runner)
  #:data ([paused bool #f])
  (dir <- read (world (record [kind "pluginConfig"] [name "dir"])))
  (cmd <- read (world (record [kind "pluginConfig"] [name "command"])))
  (when (not (present? dir)) (fail "testwatch: config dir is missing"))
  (when (not (present? cmd)) (fail "testwatch: config command is missing"))
  (d <- read data)
  (c <- resource calls)
  (st <- resource "dsh/testwatch/state.cjs" c dir cmd)
  (when (not (field d paused))
    (resource watch dir (js "dsh/testwatch/payload.cjs" "changed" st) (record [recursive #t])))
  (provide runner (record [state st]))
  (spawn testwatch-tools)
  (spawn testwatch-page)
  (on "testwatch/pause" (x)
    (update-data [paused (field x paused)])))
