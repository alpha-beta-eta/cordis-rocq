#lang racket
;科普第 11 篇《父子插件与事件里的效应》的配套代码. 运行: racket 11-children.rkt

;;; 插件: 名字, 加载函数, 攒下的逆
(struct plugin (name load [undos #:mutable]))
(define (make-plugin name load) (plugin name load '()))

(define (perform! p effect)
  (define undo (effect))
  (set-plugin-undos! p (cons undo (plugin-undos p)))
  undo)

(define (dispose! p)
  (for-each (lambda (undo) (undo)) (plugin-undos p))
  (set-plugin-undos! p '()))

(define (install! p)
  ((plugin-load p) p)
  p)

;;; 子插件: 装上子插件是父插件的一个效应, 逆是卸掉子插件
;返回一个函数, 调用它就提前单独卸掉这个子插件 (同时从父插件的逆里拿掉这一项)
(define (spawn! parent child)
  (define undo
    (perform! parent (lambda ()
                       (install! child)
                       (lambda () (dispose! child)))))
  (lambda ()
    (set-plugin-undos! parent (remove undo (plugin-undos parent)))
    (undo)))

;;; 外界: 一张命令表, 一张提示片段表
(define commands (make-hash))
(define prompts (make-hash))

(define (add-command name)
  (lambda ()
    (hash-set! commands name #t)
    (lambda () (hash-remove! commands name))))

(define (add-prompt key text)
  (lambda ()
    (hash-set! prompts key text)
    (lambda () (hash-remove! prompts key))))

;;; 例子插件
;toolkit 打包了两个小插件
(define (command-plugin name)
  (make-plugin name (lambda (p) (perform! p (add-command name)))))

(define toolkit
  (make-plugin "toolkit"
               (lambda (p)
                 (spawn! p (command-plugin "git"))
                 (spawn! p (command-plugin "shell")))))

;watcher 对每个开始工作的 agent 做一件事, agent 结束时单独撤掉
(define stoppers (make-hash))
(define watcher (make-plugin "watcher" (lambda (p) (void))))

(define (agent-start! agent)
  (define reaction
    (make-plugin (format "watcher/~a" agent)
                 (lambda (q) (perform! q (add-prompt agent "当前目录: ~/work")))))
  (hash-set! stoppers agent (spawn! watcher reaction)))

(define (agent-end! agent)
  ((hash-ref stoppers agent))
  (hash-remove! stoppers agent))

(define (show title)
  (printf "~a\n  命令: ~a  提示片段: ~a\n" title
          (sort (hash-keys commands) string<?)
          (sort (hash-keys prompts) string<?)))

(define (demo)
  (install! toolkit)
  (show "装上 toolkit")
  (dispose! toolkit)
  (show "卸掉 toolkit")

  (install! watcher)
  (agent-start! "a1")
  (agent-start! "a2")
  (show "watcher 运行中, 两个 agent 开始工作")
  (agent-end! "a1")
  (show "a1 结束")
  (dispose! watcher)
  (show "卸掉 watcher"))

(module+ main
  (demo))
