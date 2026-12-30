#lang s-exp "../lang.rkt"
;; late.rkt 的手写展开 (edsl/PARTS.md 3.3).
(define-plugin caller/late-llm
  #:host dsh
  #:local (caller/late-llm%env)
  #:inject (llm)
  (env <- read caller/late-llm%env)
  (v <- read llm)
  (resource cell-set (field env l) v))

(define-plugin caller/late-commands
  #:host dsh
  #:local (caller/late-commands%env)
  #:inject (commands)
  (env <- read caller/late-commands%env)
  (v <- read commands)
  (resource cell-set (field env c) v))

(define-plugin caller/tool
  #:host dsh
  #:local (caller/tool%env)
  #:inject (tools)
  (env <- read caller/tool%env)
  (l <- resource cell (field env l))
  (h <- resource "payload/late.cjs" "tool" (record [llm l]) (field env e))
  (put tools (record [name "t"] [description "d"] [parameters (record)] [output (record [schema (record)] [render (js "payload/latecall.js")])]
                     [execute (js "payload/latecall.js" l h)])))

(define-plugin caller/own-late-llm
  #:host dsh
  #:local (caller/own-late-llm%env)
  #:inject (llm)
  (env <- read caller/own-late-llm%env)
  (v <- read llm)
  (resource cell-set (field env m) v))

(define-plugin caller/own
  #:host dsh
  #:provide (caller/own-late-llm%env)
  (m <- resource cell)
  (provide caller/own-late-llm%env (record [m m]))
  (spawn caller/own-late-llm)
  (resource "payload/late.cjs" "own" (record [llm m])))

(define-plugin caller
  #:host dsh
  #:inject (config)
  #:provide (caller/late-llm%env caller/late-commands%env caller/tool%env)
  (cfg <- read config)
  (l <- resource cell)
  (provide caller/late-llm%env (record [l l]))
  (spawn caller/late-llm)
  (c <- resource cell)
  (provide caller/late-commands%env (record [c c]))
  (spawn caller/late-commands)
  (e <- resource "payload/late.cjs" "outer" (record [llm l] [commands (list c)]))
  (provide caller/tool%env (record [l l] [e e]))
  (spawn caller/tool)
  (spawn caller/own))
