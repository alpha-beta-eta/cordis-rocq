#lang racket
;科普第 12 篇《结果不依赖次序》的配套代码. 运行: racket 12-order-free.rkt
;同一组插件, 用随机的安装顺序和随机的加载次序跑很多遍, 看最后的状态有几种.

;;; 插件: 名字, 依赖, 加载函数, 攒下的逆, 状态
(struct plugin (name inject load [undos #:mutable] [state #:mutable]))
(define (make-plugin name inject load) (plugin name inject load '() 'pending))

(define (perform! p effect)
  (define undo (effect))
  (set-plugin-undos! p (cons undo (plugin-undos p)))
  undo)

(define (dispose! p)
  (for-each (lambda (undo) (undo)) (plugin-undos p))
  (set-plugin-undos! p '()))

;;; 外界: 服务表 (名字 -> 提供者的名字), 提示符的登记 (编号 优先级 插件名 值)
(define services (make-hash))
(define prompt-entries '())
(define next-id 0)

(define (provide! p name)
  (perform! p (lambda ()
                (when (hash-has-key? services name)
                  (error "服务已经有人提供了" name))
                (hash-set! services name (plugin-name p))
                (lambda () (hash-remove! services name)))))

(define (want-prompt! p priority value)
  (perform! p (lambda ()
                (set! next-id (+ next-id 1))
                (define entry (list next-id priority (plugin-name p) value))
                (set! prompt-entries (cons entry prompt-entries))
                (lambda () (set! prompt-entries (remove entry prompt-entries))))))

;两种推导规则
(define (prompt/latest)
  (if (null? prompt-entries) "$ " (fourth (argmax first prompt-entries))))
(define (prompt/priority)
  ;优先级高的胜出; 一样高时按插件名, 与登记的先后无关
  (define (better a b)
    (or (> (second a) (second b))
        (and (= (second a) (second b)) (string<? (third a) (third b)))))
  (if (null? prompt-entries) "$ " (fourth (first (sort prompt-entries better)))))
(define current-prompt prompt/priority)

;;; 运行时: 装上的插件里, 随便挑一个依赖到齐的去加载
(define (load! p)
  (with-handlers ([exn:fail? (lambda (e) (dispose! p) (set-plugin-state! p 'failed))])
    ((plugin-load p) p)
    (set-plugin-state! p 'active)))

(define (ready? p)
  (andmap (lambda (name) (hash-has-key? services name)) (plugin-inject p)))

(define (settle! installed)
  (define candidates
    (filter (lambda (p) (and (eq? (plugin-state p) 'pending) (ready? p))) installed))
  (unless (null? candidates)
    (load! (list-ref candidates (random (length candidates))))
    (settle! installed)))

;跑一遍: 按随机顺序一个个装上, 每装一个就让运行时随机地追上
(define (run-once make-plugins)
  (hash-clear! services)
  (set! prompt-entries '())
  (define installed '())
  (for ([p (shuffle (make-plugins))])
    (set! installed (cons p installed))
    (settle! installed))
  (list (sort (map (lambda (p) (format "~a=~a" (plugin-name p) (plugin-state p))) installed)
              string<?)
        (sort (hash->list services) symbol<? #:key car)
        (format "提示符~s" (current-prompt))))

(define (outcomes title make-plugins)
  (define results (remove-duplicates (for/list ([i 200]) (run-once make-plugins))))
  (printf "~a: ~a 种结果\n" title (length results))
  (for ([r results]) (printf "  ~a\n" r)))

;;; 几组插件
(define (tools)
  (list (make-plugin "core" '() (lambda (p) (provide! p 'commands)))
        (make-plugin "shell" '(commands) (lambda (p) (provide! p 'terminal)))
        (make-plugin "git" '(commands terminal) (lambda (p) (void)))
        (make-plugin "theme" '(terminal) (lambda (p) (want-prompt! p 1 "λ> ")))
        (make-plugin "root" '(terminal) (lambda (p) (want-prompt! p 2 "# ")))))

(define (databases)
  (list (make-plugin "sqlite" '() (lambda (p) (provide! p 'database)))
        (make-plugin "mysql" '() (lambda (p) (provide! p 'database)))
        (make-plugin "report" '(database) (lambda (p) (void)))))

(define (prompts)
  (list (make-plugin "a" '() (lambda (p) (want-prompt! p 1 "λ> ")))
        (make-plugin "b" '() (lambda (p) (want-prompt! p 1 "# ")))))

(define (demo)
  (random-seed 12)
  (outcomes "命令与提示符 (按优先级)" tools)
  (outcomes "两个插件提供同名服务" databases)
  (set! current-prompt prompt/latest)
  (outcomes "提示符: 后登记的胜出" prompts)
  (set! current-prompt prompt/priority)
  (outcomes "提示符: 按优先级, 一样高时按插件名" prompts))

(module+ main
  (demo))
