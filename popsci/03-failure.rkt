#lang racket
;科普第 3 篇《失败与回滚》的配套代码. 运行: racket 03-failure.rkt

;;; 外界: 一张命令表
(define commands (make-hash))

;;; 插件: 名字, 加载函数, 攒下的逆 (后攒的在前面), 状态
(struct plugin (name load [undos #:mutable] [state #:mutable]))

(define (make-plugin name load) (plugin name load '() 'new))

(define (perform! p effect)
  (define undo (effect))
  (set-plugin-undos! p (cons undo (plugin-undos p)))
  undo)

;后做的先撤. 某个逆出错时记一笔, 接着撤剩下的.
(define (dispose! p)
  (for-each (lambda (undo)
              (with-handlers ([exn:fail? (lambda (e)
                                           (printf "  (撤销出错, 记下后继续: ~a)\n" (exn-message e)))])
                (undo)))
            (plugin-undos p))
  (set-plugin-undos! p '()))

;装上: 运行加载函数; 中途出错就把已经做的撤掉, 停在 failed
(define (install! p)
  (with-handlers ([exn:fail? (lambda (e)
                               (printf "  ~a 加载失败: ~a\n" (plugin-name p) (exn-message e))
                               (dispose! p)
                               (set-plugin-state! p 'failed))])
    ((plugin-load p) p)
    (set-plugin-state! p 'active)))

;;; 效应
(define (add-command name)
  (lambda ()
    (hash-set! commands name #t)
    (lambda () (hash-remove! commands name))))

;不经运行时, 直接改命令表, 返回撤销的办法 (留给插件自己保管)
(define (add-command/raw! name)
  (hash-set! commands name #t)
  (lambda () (hash-remove! commands name)))

;;; 三个插件

;做到第三件事时出错
(define good
  (make-plugin "good"
               (lambda (p)
                 (perform! p (add-command "ls"))
                 (perform! p (add-command "cat"))
                 (error "配置里缺少 root 目录"))))

;把逆攒在自己手里, 打算最后一起交给运行时; 还没交就出错了
(define late
  (make-plugin "late"
               (lambda (p)
                 (define u1 (add-command/raw! "git"))
                 (define u2 (add-command/raw! "diff"))
                 (error "连不上仓库")
                 (perform! p (lambda () (lambda () (u2) (u1)))))))

;一个逆本身会出错
(define flaky
  (make-plugin "flaky"
               (lambda (p)
                 (perform! p (add-command "ping"))
                 (perform! p (lambda () (lambda () (error "日志文件已被删除")))))))

(define (show title)
  (printf "~a\n  命令: ~a\n" title (sort (hash-keys commands) string<?)))

(define (demo)
  (install! good)
  (show (format "good 的状态: ~a" (plugin-state good)))
  (install! late)
  (show (format "late 的状态: ~a" (plugin-state late)))
  (hash-clear! commands)
  (install! flaky)
  (dispose! flaky)
  (show "flaky 装上又卸掉"))

(module+ main
  (demo))
