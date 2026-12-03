#lang racket
;科普第 7 篇《依赖与等待》的配套代码. 运行: racket 07-waiting.rkt

;;; 插件: 名字, 依赖, 加载函数, 攒下的逆, 状态 ('pending 'active 'failed)
(struct plugin (name inject load [undos #:mutable] [state #:mutable]))
(define (make-plugin name inject load) (plugin name inject load '() 'pending))

(define (perform! p effect)
  (define undo (effect))
  (set-plugin-undos! p (cons undo (plugin-undos p)))
  undo)

(define (dispose! p)
  (for-each (lambda (undo) (undo)) (plugin-undos p))
  (set-plugin-undos! p '()))

;;; 服务表
(define services (make-hash))
(define (provide! p name value)
  (perform! p (lambda ()
                (when (hash-has-key? services name)
                  (error "服务已经有人提供了" name))
                (hash-set! services name value)
                (lambda () (hash-remove! services name)))))

;;; 运行时
(define installed '())          ;装上的插件, 按装上的先后

(define (ready? p)
  (andmap (lambda (name) (hash-has-key? services name)) (plugin-inject p)))

(define (load! p)
  (with-handlers ([exn:fail? (lambda (e)
                               (dispose! p)
                               (set-plugin-state! p 'failed))])
    ((plugin-load p) p)
    (set-plugin-state! p 'active)))

;反复找一个依赖都到齐了的 pending 插件, 加载它; 找不到为止
(define (settle!)
  (define next
    (findf (lambda (p) (and (eq? (plugin-state p) 'pending) (ready? p)))
           installed))
  (when next
    (load! next)
    (settle!)))

;装上: 记下它, 然后让运行时自己追上
(define (install! p)
  (set! installed (append installed (list p)))
  (settle!))

(define (show title)
  (printf "~a:" title)
  (for-each (lambda (p) (printf " ~a=~a" (plugin-name p) (plugin-state p))) installed)
  (newline))

;;; 例子插件
(define (provider name service [inject '()])
  (make-plugin name inject (lambda (p) (provide! p service #t))))

(define (demo)
  ;shell 依赖 core 提供的 commands; 先装 shell
  (define core (provider "core" 'commands))
  (define shell (provider "shell" 'terminal '(commands)))
  (install! shell)
  (show "先装 shell")
  (install! core)
  (show "再装 core")

  ;成环: ping 要 pong 提供的服务, pong 要 ping 提供的服务
  (define ping (provider "ping" 'ping '(pong)))
  (define pong (provider "pong" 'pong '(ping)))
  (install! ping)
  (install! pong)
  (show "装上 ping 和 pong"))

(module+ main
  (demo))
