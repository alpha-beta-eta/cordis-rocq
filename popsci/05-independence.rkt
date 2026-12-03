#lang racket
;科普第 5 篇《互不干扰》的配套代码. 运行: racket 05-independence.rkt

;;; 插件与运行时: 同第 3 篇 (加载失败时回滚)
(struct plugin (name load [undos #:mutable] [state #:mutable]))
(define (make-plugin name load) (plugin name load '() 'new))

(define (perform! p effect)
  (define undo (effect))
  (set-plugin-undos! p (cons undo (plugin-undos p)))
  undo)

(define (dispose! p)
  (for-each (lambda (undo) (undo)) (plugin-undos p))
  (set-plugin-undos! p '()))

(define (install! p)
  (with-handlers ([exn:fail? (lambda (e)
                               (printf "  ~a 加载失败: ~a\n" (plugin-name p) (exn-message e))
                               (dispose! p)
                               (set-plugin-state! p 'failed))])
    ((plugin-load p) p)
    (set-plugin-state! p 'active)))

;;; 做法一: 改共享的值 (第 1 篇的写法), 逆恢复原值
(define prompt "$ ")
(define (set-prompt value)
  (lambda ()
    (define old prompt)
    (set! prompt value)
    (lambda () (set! prompt old))))

;;; 做法二: 各交一份登记, 当前值由仍在场的登记推出来
;登记是 (编号 . 值); 后登记的胜出, 没有登记时用默认值
(define prompt-entries '())
(define next-id 0)
(define (current-prompt)
  (if (null? prompt-entries) "$ " (cdr (first prompt-entries))))
(define (want-prompt value)
  (lambda ()
    (set! next-id (+ next-id 1))
    (define entry (cons next-id value))
    (set! prompt-entries (cons entry prompt-entries))
    (lambda () (set! prompt-entries (remove entry prompt-entries)))))

;;; 名字只能有一个主人: 服务表, 同名的第二次提供直接报错
(define services (make-hash))
(define (provide-service name value)
  (lambda ()
    (when (hash-has-key? services name)
      (error "服务已经有人提供了" name))
    (define entry (box value))
    (hash-set! services name entry)
    ;只删自己放进去的那一份
    (lambda ()
      (when (eq? (hash-ref services name #f) entry)
        (hash-remove! services name)))))

;;; 演示
(define (demo)
  (define (plain name effect)
    (make-plugin name (lambda (p) (perform! p effect))))

  (printf "做法一: 改共享的值\n")
  (define a1 (plain "a" (set-prompt "λ> ")))
  (define b1 (plain "b" (set-prompt "# ")))
  (install! a1) (install! b1)
  (dispose! a1) (printf "  卸掉 a: 提示符 ~s\n" prompt)
  (dispose! b1) (printf "  卸掉 b: 提示符 ~s\n" prompt)

  (printf "做法二: 各交一份登记\n")
  (define a2 (plain "a" (want-prompt "λ> ")))
  (define b2 (plain "b" (want-prompt "# ")))
  (install! a2) (install! b2)
  (dispose! a2) (printf "  卸掉 a: 提示符 ~s\n" (current-prompt))
  (dispose! b2) (printf "  卸掉 b: 提示符 ~s\n" (current-prompt))

  (printf "同名的服务\n")
  (define db1 (plain "sqlite" (provide-service "database" "sqlite")))
  (define db2 (plain "mysql" (provide-service "database" "mysql")))
  (install! db1)
  (install! db2)
  (printf "  database 由 ~a 提供, mysql 的状态: ~a\n"
          (unbox (hash-ref services "database")) (plugin-state db2)))

(module+ main
  (demo))
