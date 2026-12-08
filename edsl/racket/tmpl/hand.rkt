#lang s-exp "../lang.rkt"
;; with.rkt 手写展开的样子 (check.sh 比较两者的输出).
(define-plugin p
  #:inject (config tools)
  (x <- read config)
  (x1 <- read config)
  (put tools (record [name "a"] [run (js "x.js" "run" x1)]))
  (x2 <- read config)
  (put tools (record [name "beta"] [run (js "x.js" "run" x2)]))
  (x3 <- read config)
  (put tools (record [name "b"] [run (js "x.js" "run" x3)]))
  (x4 <- read config)
  (put tools (record [name "gamma"] [run (js "x.js" "run" x4)]))
  (x5 <- read config)
  (put tools (record [name "b"] [run (js "x.js" "run" x5)]))
  (y <- read config)
  (when (field y enabled) (put tools (record [name "y"] [run (js "x.js" "run" x y)])))
  (put tools (record [name "k"] [run (js "x.js" "k" 1)]))
  (put tools (record [name "k"] [run (js "x.js" "k" 2)])))

(define-plugin tmpl-tool-solo
  #:inject (config tools agents)
  (x <- read config)
  (put tools (record [name "solo"] [run (js "x.js" "run" x)])))
(define-plugin tmpl-tool-alpha
  #:inject (config tools)
  (x <- read config)
  (put tools (record [name "alpha"] [run (js "x.js" "run" x)])))
(define-plugin tmpl-tool-beta
  #:inject (config tools)
  (x <- read config)
  (put tools (record [name "beta"] [run (js "x.js" "run" x)])))
(define-plugin tmpl-tool-gamma
  #:inject (config tools)
  (x <- read config)
  (put tools (record [name "gamma"] [run (js "x.js" "run" x)])))

(define-plugin q
  #:inject (config tools agents)
  (spawn tmpl-tool-solo)
  (spawn tmpl-tool-alpha)
  (spawn tmpl-tool-beta)
  (spawn tmpl-tool-gamma))

(define-plugin tmpl-reader-one
  #:inject (tools config)
  (c <- read config)
  (put tools (record [name "config"] [run (js "x.js" "run" (record [config c]))]))
  (when (eq? "aone" "aone") (put tools (record [name "w"]))))
(define-plugin tmpl-reader-beta
  #:inject (tools config agents)
  (c <- read config)
  (a <- read agents)
  (put tools (record [name "config,agents"] [run (js "x.js" "run" (record [config c] [agents a]))]))
  (when (eq? "abeta" "aone") (put tools (record [name "w"]))))
