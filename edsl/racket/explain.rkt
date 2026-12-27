#lang racket/base
;;; explain.rkt —— 把分析报告 (out/<前端>/<名字>.analysis) 写成插件作者的话 (edsl/EDSL.md 7: 违反义务时说"会出什么事、
;;; 怎么改", 而不是"相遇关系不在 G 内"). 两版前端写出的 .analysis 逐字相同, 所以这里只有一份实现.
;;;
;;; 用法: racket explain.rkt out/ocaml/dsh.analysis      (没有源码位置)
;;;       gen.rkt 生成时调用 explain, 带上每个插件 define-plugin 的位置, 写出 out/racket/<名字>.report.
;;;
;;; 每条消息一行: [位置: ]错误: ... 或 [位置: ]注意: ... 错误使生成失败 (与 gen.rkt 的判断相同), 注意只是诊断
;;; (导出名或公开贡献名有多个提供者: 冲突是值, 不让任何插件失败). rank 行不报.

(require racket/string racket/list racket/match)
(provide explain explain-line)

;; "A 0, B 1" -> '(("A" . "0") ("B" . "1"))
(define (owners s)
  (for/list ([o (string-split s ", ")])
    (match (string-split o " ") [(list n p) (cons n p)] [_ (cons o "?")])))
(define (show-owners os) (string-join (for/list ([o os]) (format "~a 优先级 ~a" (car o) (cdr o))) "、"))
(define (top os)
  (define known (filter values (map (λ (o) (string->number (cdr o))) os)))
  (and (= (length known) (length os)) (pair? known)
       (let ([m (apply max known)]) (filter (λ (o) (equal? (string->number (cdr o)) m)) os))))

;; 一个插件的一条分析错误 -> 消息 (不带 "错误:"). 出自某条不变量的, 消息末尾标上它 (edsl/REFERENCE.md 第 8 节).
(define I1 " [I1 提供的线性]")
(define I2 " [I2 反应不改冻结部分]")
(define I3 " [I3 不自反馈]")
(define I4 " [I4 局部撤销只撤这一段自己做的项]")
(define I5 " [I5 先确立在场再用]")
(define (plugin-error p e)
  (match e
    [(regexp #rx"^use of (.+) before provide$" (list _ k))
     (format "插件 ~a 在提供 ~a 之前就读写了它: 自己提供的键要先 provide 再用, 否则这一步找不到 ~a, 加载失败.~a" p k k I5)]
    [(regexp #rx"^undeclared optional key (.+)$" (list _ k))
     (format "插件 ~a 把 ~a 当作可选依赖读, 但 ~a 不在 #:optional 里." p k k)]
    [(regexp #rx"^put to optional key (.+) outside a presence test$" (list _ k))
     (format (string-append "插件 ~a 在 ~a 可能缺席的地方往它 put: 可选依赖缺席时这一步找不到 ~a, 加载失败. "
                            "先 (x <- read ~a), 把 put 写进 (if (present? x) ...) 或 (when (present? x) ...) 里.~a")
             p k k k I5)]
    [(regexp #rx"^undeclared key (.+)$" (list _ k))
     (format "插件 ~a 用到了没有声明的键 ~a: 把它写进 #:inject、#:local 或 #:provide." p k)]
    [(regexp #rx"^provide in reaction (.+)$" (list _ k))
     (format "插件 ~a 在反应里提供 ~a: 反应随事件来去, 提供的键只能在启动时给出.~a" p k I2)]
    [(regexp #rx"^undeclared provide (.+)$" (list _ k))
     (format "插件 ~a 提供了没有声明的键 ~a: 把它写进 #:provide 或 #:export." p k)]
    [(regexp #rx"^a path to done misses provide (.+)$" (list _ k))
     (format (string-append "插件 ~a 有一种走法启动完了却没有提供 ~a (比如某个分支里漏了 provide): 依赖 ~a 的插件会一直等下去. "
                            "每种走法都要恰好提供一次 ~a.~a")
             p k k k I1)]
    [(regexp #rx"^a path to done provides (.+) twice$" (list _ k))
     (format "插件 ~a 有一种走法提供了两次 ~a: 第二次会因为 ~a 已被占用而失败, 整个插件随之卸下.~a" p k k I1)]
    [(regexp #rx"^live read of tools covers own tool (.+)$" (list _ n))
     (format (string-append "插件 ~a 用 #:live 读工具表, 回答里有它自己 (或它的反应) 登记的 ~a: 每次重载先撤回 ~a 再登记, 回答一变再变, "
                            "永远停不下来. 用 prefix 把自己登记的工具排除在外.~a")
             p n n I3)]
    [(regexp #rx"^live read of tools: cannot tell whether own tools are excluded$")
     (format (string-append "插件 ~a 用 #:live 读工具表, 又往 tools 登记了工具, 但名字或 prefix 不是字面量, 生成时看不出自己的工具是否排除在外; "
                            "回答若含自己的贡献, 每次重载都会改变回答, 永远停不下来. 名字与 prefix 写成字面量.~a")
             p I3)]
    [(regexp #rx"^update-data outside a reaction$")
     (format "插件 ~a 在启动程序里写了 update-data: 写即重启根, 启动程序里写会自己重启自己. 把它写在反应里.~a" p I3)]
    [(regexp #rx"^await inside a par branch$")
     (format (string-append "插件 ~a 在 par 的分支里写了 (read k #:wait): 分支停下等键时别的分支的效应没法单独撤回, 运行时在键不在时把它当作程序失败. "
                            "把它写在 par 之前.~a")
             p I4)]
    [(regexp #rx"^try inside a par branch$")
     (format (string-append "插件 ~a 在 par 的分支里写了 try: 撤到选择点会连别的分支的效应一起撤掉, 运行时把它当作程序失败. "
                            "把 try 写在 par 外面, 包住整个 par.~a")
             p I4)]
    [_ (format "插件 ~a: ~a" p e)]))

;; 一行分析报告 -> (list 种类 插件名 消息) 的列表; 种类是 'error 或 'note, 插件名用来找位置
(define (explain-line l)
  (match l
    [(regexp #rx"^rank ") '()]
    [(regexp #rx"^cycle: (.+)$" (list _ c))
     (define ns (string-split c " -> "))
     (list (list 'error (car ns)
                 (format "插件 ~a 互相等待 (~a: 依赖对方导出的名字, 或 spawn 对方), 谁都启动不了. 要拆开这个环."
                         (string-join (remove-duplicates ns) "、") c)))]
    [(regexp #rx"^local (.+) of (.+): not provided privately by an ancestor on every spawn path$" (list _ x q))
     (list (list 'error q
                 (format (string-append "子插件 ~a 的私有依赖 ~a 不是每条装上它的路径上都有祖先私有地提供: 从那样的路径装上时, "
                                        "~a 找不到 ~a, 一直等. 让每个 spawn ~a 的插件 (或它们的祖先) 私有地提供 ~a, 或者改用导出名.")
                         q x q x q x)))]
    [(regexp #rx"^spawn (.+) of (.+): not generated for this platform$" (list _ c p))
     (list (list 'error p
                 (format "插件 ~a 会 spawn ~a, 但 ~a 没有为这个平台生成 (它的 #:platform 不含这个平台): 用 platform-case 只在 ~a 有的平台上 spawn 它."
                         p c c c)))]
    [(regexp #rx"^ksub (.+): parent (.+) does not declare exported (.+)$" (list _ c p x))
     (list (list 'error p
                 (format (string-append "子插件 ~a 依赖导出名 ~a, 但父插件 ~a 没有声明这个依赖: 子插件不自己挑 ~a 的提供者, "
                                        "而是沿用父插件的选择. 在 ~a 的 #:inject (或 #:optional) 里加上 ~a.")
                         c x p x p x)))]
    [(regexp #rx"^export ([^:]+): (.+?)( \\(tie at top priority\\))?$" (list _ k os tie))
     (define o (owners os))
     (list (list 'note (car (car o))
                 (if tie
                     (format (string-append "导出名 ~a 有几个插件以同样的最高优先级提供 (~a): 并列时谁都不生效, 依赖 ~a 的插件会等到"
                                            "并列解除. 这不会让任何插件失败; 要选定一个, 给它更高的优先级.")
                             k (show-owners o) k)
                     (let ([w (car (top o))])
                       (format "导出名 ~a 有几个插件提供 (~a): 依赖 ~a 的插件用优先级最高的 ~a, 它不在时换成下一个."
                               k (show-owners o) k (car w))))))]
    [(regexp #rx"^contrib ([^ ]+) (.+) \\(public\\): (.+?)( \\(tie at top priority\\))?$" (list _ k n os tie))
     (define o (owners os))
     (define t (top o))
     (list (list 'note (car (car o))
                 (cond
                   [tie (format (string-append "几个插件可能同时往 ~a 登记同名的 ~a (~a), 最高优先级并列: 读 ~a 的一方读到的是冲突, "
                                               "哪一份都不算数. 这不会让任何插件失败; 要选定一个, 给它更高的优先级.")
                                k n (show-owners o) n)]
                   [t (format "几个插件可能同时往 ~a 登记同名的 ~a (~a): 这不会让谁失败, 读 ~a 的一方看到优先级最高的 ~a."
                              k n (show-owners o) n (car (car t)))]
                   [else (format "几个插件可能同时往 ~a 登记同名的 ~a (~a): 有的优先级不是字面量, 生成时看不出谁胜出."
                                 k n (show-owners o))])))]
    ;; 私有名的条件提到公开名 (edsl/PROTOTYPE.md 10.52, CONTRIB.md 第 4 节的 GuardsOwn)
    [(regexp #rx"^guard-public ([^:]+): (.+) \\(in ([^)]+)\\) has (.+)$" (list _ k n p ys))
     (define y (string-join (string-split ys ", ") "、"))
     (list (list 'note p
                 (format (string-append "~a 往 ~a 登记的私有名 ~a 的条件提到了公开名 ~a: ~a 生效与否随别的插件往 ~a 登记而变, "
                                        "不只由 ~a 自己的贡献决定. 这不会让任何插件失败; 要让私有名只由本插件决定, 条件里只用私有名 "
                                        "({ has: 名字, public: #f }), 或者把 ~a 也改成公开名.")
                         p k n y n y p n)))]
    ;; 经过否定的环 (edsl/PROTOTYPE.md 10.51): 是值, 不让任何插件失败
    [(regexp #rx"^unstratified ([^:]+): (.+) \\(by ([^)]+)\\)( \\(also: (.+)\\))?$" (list _ k cyc by _ also))
     (define ps (string-split by ", "))
     (define ns (remove-duplicates (string-split (regexp-replace* #rx" -not-> " cyc " -> ") " -> ")))
     (list (list 'note (car ps)
                 (format (string-append "往 ~a 登记的 ~a 的条件经过 \"没有\" 互相依赖 (~a, 由 ~a 登记): 这几份贡献同时在场时谁都不生效, "
                                        "读这些名字得到 unstratified~a. 这不会让任何插件失败; 要拆开这个环, 比如去掉其中一个否定, "
                                        "或者把它改成同名的默认值 (按优先级).")
                         k (string-join ns "、") cyc (string-join ps "、")
                         (if also (format ", 依赖它们的 ~a 也是" (string-join (string-split also ", ") "、")) ""))))]
    [(regexp #rx"^([^ :]+): paths=.* ERRORS: (.+)$" (list _ p es))
     (for/list ([e (string-split es "; ")]) (list 'error p (plugin-error p e)))]
    [(regexp #rx"^[^ :]+: paths=.* OK$") '()]
    [_ (list (list 'note #f l))]))

;; 分析报告的各行 -> 消息行. where: 插件名 -> 位置字符串或 #f
(define (explain lines [where (λ (p) #f)])
  (for*/list ([l lines] #:unless (string=? l "") [m (explain-line l)])
    (match-define (list kind p msg) m)
    (define loc (and p (where p)))
    (format "~a~a: ~a" (if loc (string-append loc ": ") "") (if (eq? kind 'error) "错误" "注意") msg)))

(module+ main
  (require racket/file)
  (define file (vector-ref (current-command-line-arguments) 0))
  (for ([m (explain (file->lines file))]) (displayln m)))
