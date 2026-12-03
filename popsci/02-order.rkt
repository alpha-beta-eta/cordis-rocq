#lang racket
;科普第 2 篇《撤销的顺序》的配套代码. 运行: racket 02-order.rkt

;;; 运行时: 同第 1 篇, 只是卸载有两种顺序可选
(struct plugin (name [undos #:mutable]))

;undos 里后攒的在前面
(define (perform! p effect)
  (define undo (effect))
  (set-plugin-undos! p (cons undo (plugin-undos p)))
  undo)

;后做的先撤 (第 1 篇用的就是这种)
(define (dispose! p)
  (for-each (lambda (undo) (undo)) (plugin-undos p))
  (set-plugin-undos! p '()))

;对照: 先做的先撤
(define (dispose/in-order! p)
  (for-each (lambda (undo) (undo)) (reverse (plugin-undos p)))
  (set-plugin-undos! p '()))

;;; 例一: 同一个插件两次修改同一项设置
(define settings (make-hash (list (cons 'prompt "$ "))))

(define (set-setting key value)
  (lambda ()
    (define old (hash-ref settings key))
    (hash-set! settings key value)
    (lambda () (hash-set! settings key old))))

;;; 例二: 先建连接, 再在连接上登记监听
;连接有一个开关和一张监听名单; 连接关了以后不能再动名单
(struct conn ([open? #:mutable] [listeners #:mutable]))
(define current-conn #f)

(define (connect)
  (lambda ()
    (define c (conn #t '()))
    (set! current-conn c)
    (lambda () (set-conn-open?! c #f))))

(define (listen name)
  (lambda ()
    (define c current-conn)
    (unless (and c (conn-open? c)) (error "还没有连接"))
    (set-conn-listeners! c (cons name (conn-listeners c)))
    (lambda ()
      (unless (conn-open? c) (error "连接已经关了, 没法取消监听" name))
      (set-conn-listeners! c (remove name (conn-listeners c))))))

;;; 演示
(define (try-dispose title dispose p)
  (with-handlers ([exn:fail? (lambda (e) (printf "~a: 出错, ~a\n" title (exn-message e)))])
    (dispose p)
    (printf "~a: 撤干净了\n" title)))

(define (demo)
  ;例一
  (define a (plugin "a" '()))
  (perform! a (set-setting 'prompt "λ> "))
  (perform! a (set-setting 'prompt "# "))
  (dispose/in-order! a)
  (printf "先做的先撤: 提示符 ~s\n" (hash-ref settings 'prompt))

  (hash-set! settings 'prompt "$ ")
  (perform! a (set-setting 'prompt "λ> "))
  (perform! a (set-setting 'prompt "# "))
  (dispose! a)
  (printf "后做的先撤: 提示符 ~s\n" (hash-ref settings 'prompt))

  ;例二
  (define b (plugin "b" '()))
  (perform! b (connect))
  (perform! b (listen "message"))
  (try-dispose "先做的先撤" dispose/in-order! b)

  (define c (plugin "c" '()))
  (perform! c (connect))
  (perform! c (listen "message"))
  (try-dispose "后做的先撤" dispose! c))

(module+ main
  (demo))
