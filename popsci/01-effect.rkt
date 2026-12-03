#lang racket
;科普第 1 篇《效应与逆》的配套代码. 运行: racket 01-effect.rkt

;;; 外界: 一张命令表, 一张设置表
(define commands (make-hash))
(define settings (make-hash (list (cons 'prompt "$ "))))

;;; 插件: 名字, 以及它攒下的逆 (后攒的在前面)
(struct plugin (name [undos #:mutable]))

;让插件 p 做一件事. effect 是一个函数: 调用它就做这件事, 并返回撤销它的办法.
;返回的逆也交给调用者, 想提前撤销时可以自己调用.
(define (perform! p effect)
  (define undo (effect))
  (set-plugin-undos! p (cons undo (plugin-undos p)))
  undo)

;卸载: 把攒下的逆逐个调用
(define (dispose! p)
  (for-each (lambda (undo) (undo)) (plugin-undos p))
  (set-plugin-undos! p '()))

;;; 两种效应

;登记一条命令. 逆只删掉这一条, 不碰表里别的东西.
(define (add-command name text)
  (lambda ()
    (hash-set! commands name text)
    (lambda () (hash-remove! commands name))))

;修改一项设置. 逆要用到修改之前的值, 所以它只能在做的那一刻生成.
(define (set-setting key value)
  (lambda ()
    (define old (hash-ref settings key))
    (hash-set! settings key value)
    (lambda () (hash-set! settings key old))))

;;; 演示
(define (show title)
  (printf "~a\n  命令: ~a\n  提示符: ~s\n"
          title
          (sort (hash-keys commands) string<?)
          (hash-ref settings 'prompt)))

(define (demo)
  (define a (plugin "a" '()))
  (define b (plugin "b" '()))

  ;1. 逆作用在撤销那一刻的表上: 卸掉 a, b 登记的命令还在
  (perform! a (add-command "ls" "列出文件"))
  (perform! b (add-command "git" "版本控制"))
  (show "a、b 都装上")
  (dispose! a)
  (show "卸掉 a")
  (dispose! b)

  ;2. 逆记住了做之前的值: 卸掉之后提示符回到原样
  (perform! a (set-setting 'prompt "λ> "))
  (show "a 改了提示符")
  (dispose! a)
  (show "卸掉 a")

  ;3. 只有逆还不够: 两个插件改同一项设置
  (perform! a (set-setting 'prompt "λ> "))
  (perform! b (set-setting 'prompt "# "))
  (dispose! a)
  (show "a、b 先后改提示符, 再卸掉 a")
  (dispose! b)
  (show "再卸掉 b"))

(module+ main
  (demo))
