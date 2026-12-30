#lang s-exp "../lang.rkt"
;; with.rkt 的手写展开 (edsl/PARTS.md 2.2). 插件与环境键的次序照 parts.rkt: 块在外层之前, 里层的块在外面的块之前.
(define-plugin p/tool
  #:host dsh
  #:local (p/tool%env)
  #:inject (tools)
  (env <- read p/tool%env)
  (put tools (record [name "t"] [description "d"] [parameters (record)] [output (record [schema (record)] [render (js "p.cjs" "r" (field env e))])]
                     [execute (js "p.cjs" "x" (field env e))])))

(define-plugin p/plain
  #:host dsh
  #:inject (commands)
  (put commands (record [name "c"] [description "d"] [handler (js "p.cjs" "h")])))

(define-plugin p/web
  #:host dsh
  #:local (p/web%env)
  #:inject (webServer)
  #:optional (sessions)
  (env <- read p/web%env)
  (s <- read sessions)
  (h <- resource "y.cjs" (field env e) s)
  (put webServer (record [kind "exact"] [path "/p"] [handler (js "p.cjs" "route" h)]))
  (on "x/y" (ev) (resource "z.cjs" ev (field env e) (field env cfg))))

(define-plugin p/other
  #:host dsh
  #:local (p/other%env)
  (env <- read p/other%env)
  (resource "o.cjs" (field (field env cfg) other)))

(define-plugin p/inner
  #:host dsh
  #:local (p/inner%env)
  #:optional (webServer)
  (env <- read p/inner%env)
  (w <- read webServer)
  (when (present? w)
    (resource "i.cjs" (field env e) (field env h) w)))

(define-plugin p/mid
  #:host dsh
  #:local (p/mid%env)
  #:inject (webServer)
  #:provide (p/inner%env)
  (env <- read p/mid%env)
  (h <- resource "m.cjs")
  (provide p/inner%env (record [e (field env e)] [h h]))
  (spawn p/inner))

(define-plugin p
  #:host dsh
  #:inject (agents config events)
  #:optional (sessions)
  #:provide (api p/tool%env p/web%env p/other%env p/mid%env)
  (a <- read agents)
  (cfg <- read config)
  (e <- resource "x.cjs" (record [agents a]))
  (provide api (record [engine e]))
  (provide p/tool%env (record [e e]))
  (spawn p/tool)
  (spawn p/plain)
  (if (field cfg web)
      ((provide p/other%env (record))
       (provide p/web%env (record [e e] [cfg cfg]))
       (spawn p/web))
      ((provide p/web%env (record))
       (if (field cfg other)
           ((provide p/other%env (record [cfg cfg]))
            (spawn p/other))
           ((provide p/other%env (record))))))
  (provide p/mid%env (record [e e]))
  (spawn p/mid)
  (put events (record [event "x"] [handler (js "p.cjs" "l" e)])))
