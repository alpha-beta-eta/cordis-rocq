#lang racket
;科普第 6 篇《服务》的配套代码. 运行: racket 06-service.rkt

;;; 插件: 名字, 声明要用的服务, 加载函数, 攒下的逆
(struct plugin (name inject load [undos #:mutable]))
(define (make-plugin name inject load) (plugin name inject load '()))

(define (perform! p effect)
  (define undo (effect))
  (set-plugin-undos! p (cons undo (plugin-undos p)))
  undo)

(define (dispose! p)
  (for-each (lambda (undo) (undo)) (plugin-undos p))
  (set-plugin-undos! p '()))

(define (install! p)
  ((plugin-load p) p))

;;; 服务表: 名字 -> (提供者 . 值)
(define services (make-hash))

;提供服务: 一个效应, 逆是收回它
(define (provide! p name value)
  (perform! p (lambda ()
                (when (hash-has-key? services name)
                  (error "服务已经有人提供了" name))
                (hash-set! services name (cons p value))
                (lambda () (hash-remove! services name)))))

;使用服务: 只能用声明过的
(define (use p name)
  (unless (member name (plugin-inject p))
    (error (format "~a 没有声明要用 ~a" (plugin-name p) name)))
  (cdr (hash-ref services name)))

(define (owner name)
  (define entry (hash-ref services name #f))
  (if entry (plugin-name (car entry)) "没有"))

;;; 例子插件
;database 提供一个服务: 一个可以存东西的表
(define database
  (make-plugin "database" '()
               (lambda (p)
                 (define rows (make-hash))
                 (provide! p 'database
                           (lambda (key value) (hash-set! rows key value))))))

;report 声明要用 database, 加载时往里存一条
(define report
  (make-plugin "report" '(database)
               (lambda (p)
                 (define save (use p 'database))
                 (save "启动时间" "09:00"))))

;sneaky 没有声明就去拿
(define sneaky
  (make-plugin "sneaky" '()
               (lambda (p) (use p 'database))))

(define (demo)
  (install! database)
  (install! report)
  (printf "database 服务的提供者: ~a\n" (owner 'database))
  (with-handlers ([exn:fail? (lambda (e) (printf "sneaky: ~a\n" (exn-message e)))])
    (install! sneaky))
  (dispose! database)
  (printf "卸掉 database 之后, 服务的提供者: ~a\n" (owner 'database)))

(module+ main
  (demo))
