#lang racket
;科普第 8 篇《先停使用者，再撤提供者》的配套代码. 运行: racket 08-guard.rkt

;;; 插件: 名字, 依赖, 加载函数, 攒下的逆, 状态, 在途的清理
(struct plugin (name inject load [undos #:mutable] [state #:mutable] [in-flight #:mutable]))
(define (make-plugin name inject load) (plugin name inject load '() 'pending '()))

(define (perform! p effect)
  (define undo (effect))
  (set-plugin-undos! p (cons undo (plugin-undos p)))
  undo)

;;; 服务表: 名字 -> (提供者 . 值)
(define services (make-hash))
(define (provide! p name value)
  (perform! p (lambda ()
                (hash-set! services name (cons p value))
                (lambda () (hash-remove! services name)))))
(define (use name) (cdr (hash-ref services name)))

;;; 一个文件服务: 关了就不能再写
(struct file ([open? #:mutable] [lines #:mutable]))
(define (write-line! f line)
  (unless (file-open? f) (error "文件已经关了, 写不进:" line))
  (set-file-lines! f (append (file-lines f) (list line))))

;;; 运行时
(define installed '())

(define (load! p)
  ((plugin-load p) p)
  (set-plugin-state! p 'active))

(define (install! . ps)
  (for-each (lambda (p) (set! installed (append installed (list p))) (load! p)) ps))

;用着 p 提供的服务的插件
(define (dependents p)
  (filter (lambda (q)
            (and (eq? (plugin-state q) 'active)
                 (ormap (lambda (name)
                          (eq? (car (hash-ref services name '(#f))) p))
                        (plugin-inject q))))
          installed))

;等在途的清理做完 (这里直接把它们做掉)
(define (drain! p)
  (for-each (lambda (task) (task)) (reverse (plugin-in-flight p)))
  (set-plugin-in-flight! p '()))

;卸载一个插件. guard: 先停使用者; wait: 卸载时等它在途的清理
(define (unload! p #:guard guard #:wait wait)
  (when guard
    (for-each (lambda (q) (unload! q #:guard guard #:wait wait)) (dependents p)))
  (when wait (drain! p))
  (for-each (lambda (undo) (undo)) (plugin-undos p))
  (set-plugin-undos! p '())
  (set-plugin-state! p 'pending))

;提前撤掉一个效应, 它的清理是异步的: 从插件的逆里拿掉, 清理放进在途
(define (stop-early! p undo)
  (set-plugin-undos! p (remove undo (plugin-undos p)))
  (undo))

;;; 例子插件
(define (make-report-file)
  (make-plugin "report-file" '()
               (lambda (p)
                 (define f (file #t '()))
                 (perform! p (lambda () (lambda () (set-file-open?! f #f))))
                 (provide! p 'report-file f))))

;停下时往文件里写一行
(define (make-worker)
  (make-plugin "worker" '(report-file)
               (lambda (p)
                 (define f (use 'report-file))
                 (perform! p (lambda () (lambda () (write-line! f "worker 停止")))))))

;停下时的那一行要异步写: 先放进在途, 过一会儿才真正写
(define the-stop #f)
(define (make-async-worker)
  (make-plugin "async-worker" '(report-file)
               (lambda (p)
                 (define f (use 'report-file))
                 (set! the-stop
                       (perform! p (lambda ()
                                     (lambda ()
                                       (set-plugin-in-flight!
                                        p (cons (lambda () (write-line! f "async-worker 停止"))
                                                (plugin-in-flight p))))))))))

;;; 演示
(define (scene title thunk)
  (set! installed '())
  (hash-clear! services)
  (with-handlers ([exn:fail? (lambda (e) (printf "~a: 出错, ~a\n" title (exn-message e)))])
    (thunk)
    (printf "~a: 没问题\n" title)))

(define (demo)
  (scene "不守卫, 直接卸掉 report-file"
         (lambda ()
           (define rf (make-report-file))
           (define w (make-worker))
           (install! rf w)
           (unload! rf #:guard #f #:wait #t)
           (unload! w #:guard #f #:wait #t)))
  (scene "守卫: 先停 worker, 再撤 report-file"
         (lambda ()
           (define rf (make-report-file))
           (install! rf (make-worker))
           (unload! rf #:guard #t #:wait #t)))
  (scene "提前停下的清理还在途, 卸载时不等它"
         (lambda ()
           (define rf (make-report-file))
           (define aw (make-async-worker))
           (install! rf aw)
           (stop-early! aw the-stop)
           (unload! rf #:guard #t #:wait #f)
           (drain! aw)))
  (scene "提前停下的清理还在途, 卸载时等它"
         (lambda ()
           (define rf (make-report-file))
           (define aw (make-async-worker))
           (install! rf aw)
           (stop-early! aw the-stop)
           (unload! rf #:guard #t #:wait #t))))

(module+ main
  (demo))
