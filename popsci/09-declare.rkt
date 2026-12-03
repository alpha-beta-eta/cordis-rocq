#lang racket
;科普第 9 篇《声明，而不是编排》的配套代码. 运行: racket 09-declare.rkt

;;; 插件: 名字, 依赖, 加载函数, 攒下的逆, 状态, 加载次数
(struct plugin (name inject load [undos #:mutable] [state #:mutable] [loads #:mutable]))
(define (make-plugin name inject load) (plugin name inject load '() 'pending 0))

(define (perform! p effect)
  (define undo (effect))
  (set-plugin-undos! p (cons undo (plugin-undos p)))
  undo)

;;; 服务表: 名字 -> 提供者
(define services (make-hash))
(define (provide! p name)
  (perform! p (lambda ()
                (hash-set! services name p)
                (lambda () (hash-remove! services name)))))

;;; 用户只管这一样: 想装哪些插件
(define wanted '())
(define (want! p)
  (set! wanted (append wanted (list p)))
  (reconcile!))
(define (unwant! p)
  (set! wanted (remove p wanted))
  (unload! p)
  (reconcile!))

;;; 运行时
(define (ready? p)
  (andmap (lambda (name) (hash-has-key? services name)) (plugin-inject p)))

;正在用 p 提供的服务的插件
(define (dependents p)
  (filter (lambda (q)
            (and (eq? (plugin-state q) 'active)
                 (ormap (lambda (name) (eq? (hash-ref services name #f) p))
                        (plugin-inject q))))
          wanted))

;先停使用者, 再撤自己 (第 8 篇); 卸掉的插件回到等待
(define (unload! p)
  (for-each unload! (dependents p))
  (for-each (lambda (undo) (undo)) (plugin-undos p))
  (set-plugin-undos! p '())
  (set-plugin-state! p 'pending))

(define (load! p)
  ((plugin-load p) p)
  (set-plugin-loads! p (+ (plugin-loads p) 1))
  (set-plugin-state! p 'active))

;依赖到齐了的等待中的插件, 加载; 直到没有为止 (第 7 篇)
(define (reconcile!)
  (define next
    (findf (lambda (p) (and (eq? (plugin-state p) 'pending) (ready? p))) wanted))
  (when next
    (load! next)
    (reconcile!)))

;重启: 卸掉, 再让运行时追上
(define (restart! p)
  (unload! p)
  (reconcile!))

(define (show title)
  (printf "~a:" title)
  (for-each (lambda (p)
              (printf " ~a=~a(加载~a次)" (plugin-name p) (plugin-state p) (plugin-loads p)))
            wanted)
  (newline))

;;; 例子插件
(define core (make-plugin "core" '() (lambda (p) (provide! p 'commands))))
(define shell (make-plugin "shell" '(commands) (lambda (p) (provide! p 'terminal))))
(define git (make-plugin "git" '(commands terminal) (lambda (p) (void))))

(define (demo)
  (want! git)
  (want! shell)
  (show "想要 git, shell")
  (want! core)
  (show "再想要 core")
  (unwant! core)
  (show "不要 core 了")
  (want! core)
  (show "又想要 core")
  (restart! core)
  (show "重启 core"))

(module+ main
  (demo))
