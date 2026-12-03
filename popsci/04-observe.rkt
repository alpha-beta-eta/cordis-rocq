#lang racket
;科普第 4 篇《复原到"看起来一样"》的配套代码. 运行: racket 04-observe.rkt

;;; 外界: 一个事件服务
;内部: 监听记录的列表, 每条记录是 (编号 . 处理器名); 还有一个只增不减的编号计数器
(define listeners '())
(define next-id 0)

;使用者能看到的只有这一样: 事件发生时, 处理器按什么顺序被调用
(define (dispatch-order)
  (map cdr listeners))

;;; 插件与运行时: 同前几篇
(struct plugin (name [undos #:mutable]))

(define (perform! p effect)
  (define undo (effect))
  (set-plugin-undos! p (cons undo (plugin-undos p)))
  undo)

(define (dispose! p)
  (for-each (lambda (undo) (undo)) (plugin-undos p))
  (set-plugin-undos! p '()))

;;; 效应: 登记一个处理器, 放在末尾或 (prepend) 最前面
;逆按编号删掉这一条, 其余记录的相对顺序不变; 编号计数器不回退
(define (on handler #:prepend [prepend #f])
  (lambda ()
    (set! next-id (+ next-id 1))
    (define entry (cons next-id handler))
    (set! listeners (if prepend
                        (cons entry listeners)
                        (append listeners (list entry))))
    (lambda () (set! listeners (remove entry listeners)))))

;对照: 逆把这一条删掉, 却顺手把剩下的按处理器名排了序
(define (on/sorting handler)
  (lambda ()
    (set! next-id (+ next-id 1))
    (define entry (cons next-id handler))
    (set! listeners (append listeners (list entry)))
    (lambda ()
      (set! listeners (sort (remove entry listeners) string<? #:key cdr)))))

;;; 演示
(define (show title)
  (printf "~a\n  内部: ~a, 计数器 ~a\n  调用顺序: ~a\n"
          title listeners next-id (dispatch-order)))

(define (demo)
  (define b (plugin "b" '()))
  (define a (plugin "a" '()))
  (perform! b (on "log"))
  (perform! b (on "audit"))
  (show "只装 b")
  (define before (dispatch-order))

  (perform! a (on "auth" #:prepend #t))
  (perform! a (on "stats"))
  (show "再装 a")
  (dispose! a)
  (show "卸掉 a")
  (printf "  和装 a 之前看起来一样吗? ~a\n" (equal? before (dispatch-order)))

  (define c (plugin "c" '()))
  (perform! c (on/sorting "trace"))
  (dispose! c)
  (show "装上又卸掉 c (逆会排序)")
  (printf "  和装 c 之前看起来一样吗? ~a\n" (equal? before (dispatch-order))))

(module+ main
  (demo))
