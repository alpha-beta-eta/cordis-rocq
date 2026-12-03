#lang racket
;科普第 10 篇《异步加载与中途变化》的配套代码. 运行: racket 10-async.rkt
;两个插件: core 提供命令表, 一步就加载好; shell 分三步往命令表里登记命令.
;运行时一次只往前走一步 (tick!), 用户可以在两步之间插进来.

(struct plugin (name [phase #:mutable] [undos #:mutable] [remaining #:mutable] [wanted #:mutable]))
;core 的 phase: 'gone 'active 'leaving;  shell 的 phase: 'pending 'loading 'active
(define core (plugin "core" 'gone '() '() #f))
(define shell (plugin "shell" 'pending '() '() #t))
(define table (make-hash))

(define (say fmt . args)
  (printf "  ~a\n" (apply format fmt args)))

(define (core-up?) (eq? (plugin-phase core) 'active))

(define (register! name)
  (hash-set! table name #t)
  (set-plugin-undos! shell (cons (lambda () (hash-remove! table name)) (plugin-undos shell))))

(define (undo-all! p)
  (for-each (lambda (undo) (undo)) (plugin-undos p))
  (set-plugin-undos! p '()))

;;; 用户的动作
(define (want-core!)
  (set-plugin-wanted! core #t)
  (when (eq? (plugin-phase core) 'gone)
    (set-plugin-phase! core 'active)
    (say "core: 加载完毕, 提供命令表")))

(define (unwant-core!)
  (set-plugin-wanted! core #f)
  (set-plugin-phase! core 'leaving)
  (say "core: 用户不要了, 准备撤掉 (要先等使用者)"))

;;; 运行时往前走一步. policy 决定加载途中依赖要走时怎么办:
;  'stop: 在下一步之前停下;  'finish: 让加载跑完, 再整个撤掉
;返回 #f 表示没有可做的事
(define (tick! policy)
  (define shell-phase (plugin-phase shell))
  (cond
    [(eq? shell-phase 'loading)
     (define stale (not (core-up?)))
     (cond
       [(and stale (eq? policy 'stop))
        (say "shell: 依赖要走了, 不再往下走, 撤掉已做的")
        (undo-all! shell)
        (set-plugin-phase! shell 'pending)]
       [else
        (define name (first (plugin-remaining shell)))
        (register! name)
        (set-plugin-remaining! shell (rest (plugin-remaining shell)))
        (say "shell: 登记 ~a~a" name (if stale " (这次加载已经过时)" ""))
        (when (null? (plugin-remaining shell))
          (cond [stale
                 (say "shell: 加载跑完了, 但已经过时, 整个撤掉")
                 (undo-all! shell)
                 (set-plugin-phase! shell 'pending)]
                [else
                 (say "shell: 加载完毕")
                 (set-plugin-phase! shell 'active)]))])
     #t]
    [(and (eq? shell-phase 'active) (not (core-up?)))
     (say "shell: 依赖要走了, 卸载")
     (undo-all! shell)
     (set-plugin-phase! shell 'pending)
     #t]
    [(eq? (plugin-phase core) 'leaving)
     ;走到这里 shell 一定已经停了
     (cond [(plugin-wanted core)
            (set-plugin-phase! core 'active)
            (say "core: 撤掉了; 用户又要回来了, 重新加载")]
           [else
            (set-plugin-phase! core 'gone)
            (say "core: 使用者都停了, 撤掉")])
     #t]
    [(and (eq? shell-phase 'pending) (core-up?))
     (say "shell: 依赖到齐, 开始加载")
     (set-plugin-phase! shell 'loading)
     (set-plugin-remaining! shell (list "ls" "cat" "grep"))
     #t]
    [else #f]))

(define (run! policy)
  (when (tick! policy) (run! policy)))

(define (reset!)
  (set-plugin-phase! core 'gone)
  (set-plugin-phase! shell 'pending)
  (set-plugin-undos! shell '())
  (hash-clear! table))

(define (finish)
  (printf "  => shell=~a, 命令表: ~a\n" (plugin-phase shell) (sort (hash-keys table) string<?)))

(define (demo)
  (for ([policy '(stop finish)])
    (reset!)
    (printf "~a: 加载到一半, 用户不要 core 了\n" policy)
    (want-core!)
    (tick! policy)
    (tick! policy)
    (unwant-core!)
    (run! policy)
    (finish))

  (reset!)
  (printf "stop: 加载到一半, 用户不要 core 了, 马上又要回来\n")
  (want-core!)
  (tick! 'stop)
  (tick! 'stop)
  (unwant-core!)
  (want-core!)
  (run! 'stop)
  (finish))

(module+ main
  (demo))
