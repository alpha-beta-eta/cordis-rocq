#lang racket/base
;;; sym.rkt —— 插件 EDSL 的签名 (tagless final) 与三个解释: 初始 AST, JS 生成, 静态分析.
;;;
;;; 一个解释就是一个 sym 结构体. 插件体是一个 thunk, 在 (current-sym) 下求值, 得到该解释的 repr.
;;; 程序的 repr 只能交给签名中的方法; 操作结果 (read 的续延参数) 也是 repr, 宿主层面检查不了它.

(require racket/string racket/list)
(provide (struct-out plugin) sym current-sym current-platform
         done/r fail/r read/r read?/r ext/r put/r provide/r spawn/r on/r emit/r entry/r data/r update-data/r
         resource/r if/r seq/r try/r loop/r par/r await/r
         lit/r field/r record/r list/r present/r js/r eq/r not/r
         render-ast render-js-module analyze link-check sx->string
         at/r current-at plugin-at plugin-loc render-js-module/map plugin-with-data plugin-data plugin-with-rewind plugin-rewind?)

;;; ------------------------------------------------------------------
;;; 签名
;; ext: 外部读取 (errors/Async.v 的 EExt), 请求是值, 续延收到回答. 第三个参数 w 为真时是持续的外部读取 observe
;; (edsl/PROTOTYPE.md 10.58): 同一个读取, 另外让世界在回答变了时通知运行时, 运行时重新问、回答变了即重载 (Reconfigure.v)
;; entry: 带作用域的子 fiber (each 的成员、on #:scope 的反应) 读自己实例条目的冻结值 (edsl/PROTOTYPE.md 10.49);
;; 条目键 s#i 是子 fiber 的依赖, 所以它总在场, 这一读就是 Ext/Each.v 里成员对条目键的 Read
;; emit: 发出事件 (edsl/EDSL.md 第 18 节). 不对应 Prog 的构造子: 运行时在这一刻替环境给出 Events.v 的 emit_labels
;; (一串 O-React), 程序接着走 rest
;; data、update-data: 持久数据 (edsl/PERSIST.md). data 读根这一段生命的数据, 不对应 Prog 的构造子 (数据是组件名的一部分,
;; PROPERTIES.md 4.4.1); update-data 是写即更新, 运行时给根发一次 UUpd (Reload.v), 程序接着走
;; try: 局部 catch (edsl/FREER.md 22). (try/r 主体 handler): 主体中途失败时撤到 try 之前, 改走 handler
;; loop: 有界循环 (edsl/FREER.md 24). (loop/r 列表 上界 κ): 对列表的每一项 x 走 (κ x); 不是列表或长过上界时程序失败
;; par: fiber 内的并发 (edsl/FREER.md 25). (par/r (list 分支 ...)): 至少两个分支交错着走, 全走完再接着往下
;; await: 加载中途等待 (edsl/FREER.md 26). (await/r 可选键 κ): 读这个键; 它不在时停下等它出现
(struct sym (done fail read read? ext put provide spawn on emit entry data update-data resource if seq try loop par await
             lit field record list present js eq not))
(define current-sym (make-parameter #f))
;; 生成的目标平台 (edsl/PROTOTYPE.md 10.28): 生成器在跑三个解释之前设好; platform-case 与 #:platform 按它选.
;; 不是演算的一部分, 输出里没有它: 每个平台各得一张静态的图.
(define current-platform (make-parameter "linux"))

;; name: 字符串; host: 宿主名 (字符串) 或 #f; inject/optional/provide: 字符串列表; body: (-> repr)
;; provide: 私有与导出的全部名字; exports: 导出名 . 优先级; ports: inject 与 optional 里的宿主端口 (只给链接期检查用)
;; provide 与 body 可变: 有依赖块的插件由 parts.rkt 就地换成展开以后的 (edsl/PARTS.md)
(struct plugin (name host inject local optional [provide #:mutable] exports ports [body #:mutable]))

(define-syntax-rule (define-methods [name acc] ...)
  (begin (define (name . args) (apply (acc (current-sym)) args)) ...))
(define-methods
  [done/r sym-done] [fail/r sym-fail] [read/r sym-read] [read?/r sym-read?] [ext/r sym-ext]
  [put/r sym-put] [provide/r sym-provide] [spawn/r sym-spawn] [on/r sym-on] [emit/r sym-emit] [entry/r sym-entry]
  [data/r sym-data] [update-data/r sym-update-data]
  [resource/r sym-resource] [if/r sym-if] [seq/r sym-seq] [try/r sym-try] [loop/r sym-loop] [par/r sym-par] [await/r sym-await]
  [lit/r sym-lit] [field/r sym-field] [record/r sym-record] [list/r sym-list] [present/r sym-present]
  [js/r sym-js] [eq/r sym-eq] [not/r sym-not])

;; 续延在渲染时才被调用, 所以整个渲染过程都要在 current-sym 之下进行
(define (run-under s p . args)
  (parameterize ([current-sym s])
    (define r ((plugin-body p)))
    (if (null? args) r (apply r args))))

;;; ------------------------------------------------------------------
;;; 生成名字的状态: 变量与标签各一个计数器, 按渲染顺序 (从左到右, 深度优先) 分配
(struct gen ([vars #:mutable] [labels #:mutable]))
(define (new-gen) (gen 0 0))
(define (fresh-var! g) (set-gen-vars! g (add1 (gen-vars g))) (format "x~a" (gen-vars g)))
(define (fresh-label! g) (set-gen-labels! g (add1 (gen-labels g))) (format "L~a" (gen-labels g)))

(define (json-str s)
  (string-append "\"" (string-replace (string-replace s "\\" "\\\\") "\"" "\\\"") "\""))

;;; ------------------------------------------------------------------
;;; 解释 1: 初始 AST (与 Rocq 的 Prog 对应; 也用于和 OCaml 版逐字比较)
;;; repr = (gen -> s-expr)
(define (sx->string x)
  (cond [(pair? x) (string-append "(" (string-join (map sx->string x) " ") ")")]
        [(null? x) "()"]
        [(symbol? x) (symbol->string x)]
        [(string? x) (json-str x)]
        [(exact-integer? x) (number->string x)]
        [(eq? x #t) "true"]
        [(eq? x #f) "false"]))

(define (bind-var g k)
  (define x (string->symbol (fresh-var! g)))
  (values x ((k (λ (g) `(var ,x))) g)))

(define ast-sym
  (sym (λ () (λ (g) '(done)))
       (λ (m) (λ (g) `(fail ,m)))
       (λ (k κ) (λ (g) (let-values ([(x b) (bind-var g κ)]) `(read ,k ,x ,b))))
       (λ (k κ) (λ (g) (let-values ([(x b) (bind-var g κ)]) `(read? ,k ,x ,b))))
       (λ (e κ [w #f]) (λ (g) (let ([ev (e g)]) (let-values ([(x b) (bind-var g κ)]) `(,(if w 'observe 'ext) ,ev ,x ,b)))))
       (λ (k e p) (λ (g) (let* ([e (e g)] [p (p g)]) `(put ,k ,e ,p))))
       (λ (k e p) (λ (g) (let* ([e (e g)] [p (p g)]) `(provide ,k ,e ,p))))
       (λ (c p [m #f]) (λ (g) `(,(if m 'mount 'spawn) ,(plugin-name c) ,(p g))))
       (λ (ev κ p sc)
         (λ (g)
           (define x (string->symbol (fresh-var! g)))
           (define xr (λ (g) `(var ,x)))
           (define sco (and sc (if ev `(scope ,(car sc) ,(((cadr sc) xr) g) (ports ,@(caddr sc)))
                                   `(scope ,(car sc) (ports ,@(caddr sc))))))
           (define h ((κ xr) g))
           (define rest (p g))
           (cond [(not ev) `(each ,x ,sco ,h ,rest)]
                 [sco `(on ,ev ,x ,sco ,h ,rest)]
                 [else `(on ,ev ,x ,h ,rest)])))
       (λ (ev e p) (λ (g) (let* ([e (e g)] [p (p g)]) `(emit ,ev ,e ,p))))
       (λ (κ) (λ (g) (let-values ([(x b) (bind-var g κ)]) `(entry ,x ,b))))
       (λ (κ) (λ (g) (let-values ([(x b) (bind-var g κ)]) `(data ,x ,b))))
       (λ (e p) (λ (g) (let* ([e (e g)] [p (p g)]) `(update-data ,e ,p))))
       (λ (path args κ) (λ (g) (let*-values ([(as) (for/list ([a args]) (a g))] [(x b) (bind-var g κ)])
                                 `(resource ,path ,as ,x ,b))))
       (λ (c a b) (λ (g) (let* ([c (c g)] [a (a g)] [b (b g)]) `(if ,c ,a ,b))))
       (λ (a b) (λ (g) (let* ([a (a g)] [b (b g)]) `(seq ,a ,b))))
       (λ (a b) (λ (g) (let* ([a (a g)] [b (b g)]) `(try ,a ,b))))
       (λ (e n κ) (λ (g) (let ([ev (e g)]) (let-values ([(x b) (bind-var g κ)]) `(loop ,ev ,n ,x ,b)))))
       (λ (bs) (λ (g) `(par ,@(for/list ([b bs]) (b g)))))
       (λ (k κ) (λ (g) (let-values ([(x b) (bind-var g κ)]) `(await ,k ,x ,b))))
       (λ (v) (λ (g) `(lit ,v)))
       (λ (e f) (λ (g) `(field ,(e g) ,f)))
       (λ (kvs) (λ (g) `(record ,@(for/list ([kv kvs]) (list (car kv) ((cdr kv) g))))))
       (λ (es) (λ (g) `(list ,@(for/list ([e es]) (e g)))))
       (λ (e) (λ (g) `(present ,(e g))))
       (λ (path args) (λ (g) `(js ,path ,@(for/list ([a args]) (a g)))))
       (λ (a b) (λ (g) (let* ([a (a g)] [b (b g)]) `(eq ,a ,b))))
       (λ (a) (λ (g) `(not ,(a g))))))

(define (render-ast p)
  (sx->string
   `(plugin ,(plugin-name p) ,@(if (plugin-host p) `((host ,(plugin-host p))) '())
            (inject ,@(plugin-inject p)) (local ,@(plugin-local p)) (optional ,@(plugin-optional p))
            (provide ,@(plugin-provide p))
            (export ,@(for/list ([e (plugin-exports p)]) (list (car e) (cdr e))))
            ,@(if (plugin-data p) (list (data-sx (plugin-data p))) '())
            ,@(if (plugin-rewind? p) '((rewind)) '())
            ,(run-under ast-sym p (new-gen)))))

;;; ------------------------------------------------------------------
;;; 源码位置 (edsl/EDSL.md 7: 生成的 JS 带 source map, 指回 EDSL 源码). 不是签名的一部分: lang.rkt 给每条语句包一层
;;; (at/r 位置 repr), 位置是 (源文件 行 列); 只有 JS 生成用它, 别的解释原样交回 repr. OCaml 版没有源码位置, 不生成 map,
;;; 所以两版的 JS 只差末尾那行 sourceMappingURL (check.sh 比较时去掉它).
;; JS 生成的一行 (字符串, 按 eq 认) -> 语句的位置; 插件 -> define-plugin 的位置
(define line-locs (make-weak-hasheq))
;; 持久数据的声明 (edsl/PERSIST.md 3.1): 'inherit, 或字段的列表 ((名字 类型 默认值) ...), 类型是 int、string、bool、
;; (list string)、(list int). 同源码位置一样放在旁表里, plugin 结构体不变
(define plugin-datas (make-weak-hasheq))
(define (plugin-with-data p d) (hash-set! plugin-datas p d) p)
(define (plugin-data p) (hash-ref plugin-datas p #f))
;; #:rewind (edsl/FREER.md 21): JS 生成 freer 形式, AST 多一项 (rewind)
(define plugin-rewinds (make-weak-hasheq))
(define (plugin-with-rewind p rw) (when rw (hash-set! plugin-rewinds p #t)) p)
(define (plugin-rewind? p) (hash-ref plugin-rewinds p #f))
(define (data-default-sx v) (if (list? v) `(list ,@v) v))
(define (data-sx d)
  (if (eq? d 'inherit) '(data inherit)
      `(data ,@(for/list ([f d]) (list (car f) (cadr f) (data-default-sx (caddr f)))))))
(define (data-type-js t) (json-str (if (pair? t) (string-join (map symbol->string t) " ") (symbol->string t))))
(define (data-default-js v)
  (cond [(list? v) (string-append "[" (string-join (map data-default-js v) ", ") "]")]
        [(string? v) (json-str v)] [(eq? v #t) "true"] [(eq? v #f) "false"] [else (number->string v)]))
(define (data-js d)
  (if (eq? d 'inherit) "data: \"inherit\","
      (format "data: {\"fields\": [~a]},"
              (string-join (for/list ([f d]) (format "[~a, ~a, ~a]" (json-str (car f)) (data-type-js (cadr f)) (data-default-js (caddr f)))) ", "))))
(define plugin-locs (make-weak-hasheq))
(define (plugin-at p loc) (hash-set! plugin-locs p loc) p)
(define (plugin-loc p) (hash-ref plugin-locs p #f))
;; 物化 (parts.rkt) 时是一个函数, 把位置留在项里; 平常为 #f
(define current-at (make-parameter #f))
;; JS 生成的程序 repr 是 (gen 缩进 done语句 -> 行的列表), 第一行就是这条语句的; 嵌套的 at/r 里层先记, 外层不覆盖
(define (at/r loc r)
  (cond
    [(eq? (current-sym) js-sym)
     (λ (g ind d)
       (define ls (r g ind d))
       (when (and (pair? ls) (not (hash-ref line-locs (car ls) #f))) (hash-set! line-locs (car ls) loc))
       ls)]
    [(current-at) => (λ (f) (f loc r))]
    [else r]))

;;; ------------------------------------------------------------------
;;; 解释 2: JS 生成 (目标是 runtime/rt.js 的指令)
;;; 程序 repr = (gen 缩进 done语句 -> 行的列表); 表达式 repr = (gen -> 字符串)
(define (ln ind s) (string-append (make-string (* 2 ind) #\space) s))
;; 依赖块生成的插件名里有 / (外层/块名)
(define (js-ident s) (string-replace (string-replace s "-" "_") "/" "$"))
(define (js-array ss) (string-append "[" (string-join (map json-str ss) ", ") "]"))

;; resource 的来源: 字符串是载荷模块的路径, 符号是运行时的原语 (rt.js 的 prims)
(define (resource-src path)
  (if (symbol? path)
      (format "prim(~a)" (json-str (symbol->string path)))
      (format "payload(~a)" (json-str path))))

;; 声明 #:rewind 的插件 (edsl/FREER.md 21) 生成 freer 形式: 每条指令是 return { op: 指令, next: (输出) => { 余下 } };,
;; done 是 return { done: true };. 其余插件照旧生成生成器. 两种形式由 instr 统一产生 (与 OCaml 版的 instr 相同)
(define current-freer (make-parameter #f))
;; 生成器形式的试渲染里见到 try: 插件改用 freer 形式重新生成 (render-js-plugin, 同 OCaml 版的 saw_try)
(define saw-try (make-parameter #f))
(define (done-stmt) (if (current-freer) "return { done: true };" "return;"))
;; 一条指令: x 是绑定输出的变量 (#f 不绑定), rest 是 (缩进 -> 行) 的余下程序
(define (instr ind x op rest)
  (if (current-freer)
      (append (list (ln ind (format "return { op: ~a, next: (~a) => {" op (or x "")))) (rest (add1 ind)) (list (ln ind "} };")))
      (cons (ln ind (if x (format "const ~a = yield ~a;" x op) (format "yield ~a;" op))) (rest ind))))
;; 带处理器的指令 (on、each): head 是处理器之前的部分, tail 是处理器之后的参数; 先生成处理器, 再生成余下程序
(define (handler ind head x h tail rest)
  (define hs (h (add1 ind)))
  (define rs (rest (if (current-freer) (add1 ind) ind)))
  (if (current-freer)
      (append (list (ln ind (format "return { op: ~a(~a) => {" head x))) hs
              (list (ln ind (format "}~a), next: () => {" tail))) rs (list (ln ind "} };")))
      (append (list (ln ind (format "yield ~afunction* (~a) {" head x))) hs
              (list (ln ind (format "}~a);" tail))) rs)))

(define js-sym
  (sym (λ () (λ (g ind d) (list (ln ind d))))
       (λ (m) (λ (g ind d) (if (current-freer)
                               (list (ln ind (format "return { op: I.fail(~a), next: null };" (json-str m))))
                               (list (ln ind (format "yield I.fail(~a);" (json-str m)))
                                     (ln ind "return;")))))
       (λ (k κ) (λ (g ind d)
                  (define x (fresh-var! g))
                  (instr ind x (format "I.read(~a)" (json-str k)) (λ (ind) ((κ (λ (g) x)) g ind d)))))
       (λ (k κ) (λ (g ind d)
                  (define x (fresh-var! g))
                  (instr ind x (format "I.readOpt(~a)" (json-str k)) (λ (ind) ((κ (λ (g) x)) g ind d)))))
       (λ (e κ [w #f]) (λ (g ind d)
                  (define x (fresh-var! g))
                  (define op (format "I.~a(~a)" (if w "observe" "ext") (e g)))
                  (instr ind x op (λ (ind) ((κ (λ (g) x)) g ind d)))))
       (λ (k e p) (λ (g ind d)
                    (define op (format "I.put(~a, ~a)" (json-str k) (e g)))
                    (instr ind #f op (λ (ind) (p g ind d)))))
       (λ (k e p) (λ (g ind d)
                    (define op (format "I.provide(~a, ~a)" (json-str k) (e g)))
                    (instr ind #f op (λ (ind) (p g ind d)))))
       (λ (c p [m #f]) (λ (g ind d)
                  (instr ind #f (format "I.~a(~a)" (if m "mount" "spawn") (js-ident (plugin-name c)))
                         (λ (ind) (p g ind d)))))
       (λ (ev κ p sc) (λ (g ind d)
                     (define x (fresh-var! g))
                     (define head
                       (if ev (format "I.on(~a, " (json-str ev))
                           (format "I.each({\"name\": ~a, \"ports\": ~a}, " (json-str (car sc)) (js-array (caddr sc)))))
                     (define sco (and sc ev (format "{\"name\": ~a, \"of\": (~a) => ~a, \"ports\": ~a}"
                                                    (json-str (car sc)) x (((cadr sc) (λ (g) x)) g)
                                                    (js-array (caddr sc)))))
                     (handler ind head x (λ (i) ((κ (λ (g) x)) g i (done-stmt)))
                              (if sco (format ", ~a" sco) "") (λ (i) (p g i d)))))
       (λ (ev e p) (λ (g ind d)
                     (define op (format "I.emit(~a, ~a)" (json-str ev) (e g)))
                     (instr ind #f op (λ (ind) (p g ind d)))))
       (λ (κ) (λ (g ind d)
                (define x (fresh-var! g))
                (instr ind x "I.entry()" (λ (ind) ((κ (λ (g) x)) g ind d)))))
       (λ (κ) (λ (g ind d)
                (define x (fresh-var! g))
                (instr ind x "I.data()" (λ (ind) ((κ (λ (g) x)) g ind d)))))
       (λ (e p) (λ (g ind d)
                  (define op (format "I.updateData(~a)" (e g)))
                  (instr ind #f op (λ (ind) (p g ind d)))))
       (λ (path args κ) (λ (g ind d)
                          (define as (string-join (for/list ([a args]) (a g)) ", "))
                          (define x (fresh-var! g))
                          (instr ind x (format "I.resource(~a, [~a])" (resource-src path) as)
                                 (λ (ind) ((κ (λ (g) x)) g ind d)))))
       (λ (c a b) (λ (g ind d)
                    (define cs (c g))
                    (define as (a g (add1 ind) d))
                    (define bs (b g (add1 ind) d))
                    (append (list (ln ind (format "if (~a) {" cs))) as
                            (list (ln ind "} else {")) bs (list (ln ind "}")))))
       ;; freer 形式里 break 跨不过续延的函数边界: a 之后的 b 写成一个局部函数, a 走完调它
       (λ (a b) (λ (g ind d)
                  (define l (fresh-label! g))
                  (cond
                    [(current-freer)
                     (define as (a g ind (format "return ~a();" l)))
                     (define bs (b g (add1 ind) d))
                     (append (list (ln ind (format "const ~a = () => {" l))) bs (list (ln ind "};")) as)]
                    [else
                     (define as (a g (add1 ind) (format "break ~a;" l)))
                     (append (list (ln ind (format "~a: {" l))) as (list (ln ind "}")) (b g ind d))])))
       ;; 选择点 (rt.js 的 I.try、I.endTry): handler 是一个节点 (立即调用的函数交回它), 主体走完先交出 I.endTry() 再接 d.
       ;; handler 先生成 (输出里在前)
       (λ (a b) (λ (g ind d)
                  (cond
                    [(not (current-freer)) (set-box! (saw-try) #t) '()]
                    [else
                     (define hs (b g (add1 ind) d))
                     (define bs (a g (add1 ind) (format "return { op: I.endTry(), next: () => { ~a } };" d)))
                     (append (list (ln ind "return { op: I.try((() => {")) hs
                             (list (ln ind "})()), next: () => {")) bs (list (ln ind "} };")))])))
       ;; 有界循环: 先查是长度至多 n 的列表 (否则程序失败). 生成器形式是 for ... of, 每一项走完 continue; freer 形式里
       ;; continue 跨不过续延的函数边界, 写成按下标递归的局部函数 L(i), 每一项走完调 L(i + 1), 走到末尾接 d (同 OCaml 版)
       (λ (e n κ) (λ (g ind d)
                    (define xs (fresh-var! g)) (define l (fresh-label! g)) (define i (fresh-var! g)) (define x (fresh-var! g))
                    (define es (e g))
                    (define bad (json-str (format "loop: not a list of at most ~a" n)))
                    (define check (list (ln ind (format "const ~a = ~a;" xs es))
                                        (ln ind (format "if (!(Array.isArray(~a) && ~a.length <= ~a)) {" xs xs n))))
                    (if (current-freer)
                        (append check
                                (list (ln (add1 ind) (format "return { op: I.fail(~a), next: null };" bad)) (ln ind "}")
                                      (ln ind (format "const ~a = (~a) => {" l i))
                                      (ln (add1 ind) (format "if (~a === ~a.length) {" i xs)) (ln (+ ind 2) d) (ln (add1 ind) "}")
                                      (ln (add1 ind) (format "const ~a = ~a[~a];" x xs i)))
                                ((κ (λ (g) x)) g (add1 ind) (format "return ~a(~a + 1);" l i))
                                (list (ln ind "};") (ln ind (format "return ~a(0);" l))))
                        (append check
                                (list (ln (add1 ind) (format "yield I.fail(~a);" bad)) (ln (add1 ind) "return;") (ln ind "}")
                                      (ln ind (format "for (const ~a of ~a) {" x xs)))
                                ((κ (λ (g) x)) g (add1 ind) "continue;")
                                (list (ln ind "}") (ln ind d))))))
       ;; 并发 (rt.js 的 I.par): 每个分支是一个节点 (立即调用的函数交回它), 走到 { done: true }; 全走完接 d (同 OCaml 版)
       (λ (bs) (λ (g ind d)
                 (cond
                   [(not (current-freer)) (set-box! (saw-try) #t) '()]
                   [else
                    (define rs (for/list ([b bs]) (b g (add1 ind) (done-stmt))))
                    (append (list (ln ind "return { op: I.par([(() => {"))
                            (append* (add-between rs (list (ln ind "})(), (() => {"))))
                            (list (ln ind "})()]), next: () => {") (ln (add1 ind) d) (ln ind "} };")))])))
       ;; 加载中途等待 (rt.js 的 I.await): 读法同 read; 生成器形式里见到它也改用 freer 形式 (同 OCaml 版)
       (λ (k κ) (λ (g ind d)
                  (if (current-freer)
                      (let ([x (fresh-var! g)])
                        (instr ind x (format "I.await(~a)" (json-str k)) (λ (ind) ((κ (λ (g) x)) g ind d))))
                      (begin (set-box! (saw-try) #t) '()))))
       (λ (v) (λ (g) (cond [(string? v) (json-str v)]
                           [(exact-integer? v) (number->string v)]
                           [v "true"] [else "false"])))
       (λ (e f) (λ (g) (format "~a[~a]" (e g) (json-str f))))
       (λ (kvs) (λ (g) (string-append
                         "{" (string-join (for/list ([kv kvs])
                                            (format "~a: ~a" (json-str (car kv)) ((cdr kv) g)))
                                          ", ") "}")))
       (λ (es) (λ (g) (string-append "[" (string-join (for/list ([e es]) (e g)) ", ") "]")))
       (λ (e) (λ (g) (format "(~a != null)" (e g))))
       (λ (path args) (λ (g) (format "I.lazy(~a, [~a])" (json-str path)
                                     (string-join (for/list ([a args]) (a g)) ", "))))
       (λ (a b) (λ (g) (format "(~a === ~a)" (a g) (b g))))
       (λ (a) (λ (g) (format "(!~a)" (a g))))))

(define (render-js-plugin p)
  (define rw (plugin-rewind? p))
  ;; 生成器形式先试一遍: 用了 try 的插件也生成 freer 形式
  (define seen (box #f))
  (define body0 (parameterize ([current-freer rw] [saw-try seen]) (run-under js-sym p (new-gen) 2 (done-stmt))))
  (define fr (or rw (unbox seen)))
  (define body (if (and fr (not rw))
                   (parameterize ([current-freer #t] [saw-try seen]) (run-under js-sym p (new-gen) 2 (done-stmt)))
                   body0))
  (append
   (list (let ([l (format "const ~a = {" (js-ident (plugin-name p)))])
           (when (plugin-loc p) (hash-set! line-locs l (plugin-loc p)))
           l)
         (ln 1 (format "name: ~a," (json-str (plugin-name p)))))
   (if (plugin-host p) (list (ln 1 (format "host: ~a," (json-str (plugin-host p))))) '())
   (list (ln 1 (format "inject: ~a," (js-array (plugin-inject p))))
         (ln 1 (format "local: ~a," (js-array (plugin-local p))))
         (ln 1 (format "optional: ~a," (js-array (plugin-optional p))))
         (ln 1 (format "provide: ~a," (js-array (plugin-provide p))))
         (ln 1 (format "exports: {~a}," (string-join (for/list ([e (plugin-exports p)]) (format "~a: ~a" (json-str (car e)) (cdr e))) ", "))))
   (if (plugin-data p) (list (ln 1 (data-js (plugin-data p)))) '())
   (cond [rw (list (ln 1 "freer: true,") (ln 1 "rewind: true,") (ln 1 "body: () => {"))]
         [fr (list (ln 1 "freer: true,") (ln 1 "body: () => {"))]
         [else (list (ln 1 "body: function* () {"))])
   body
   (list (ln 1 "},") "};" "")))

(define (render-js-module ps) (string-join (render-js-lines ps) "\n"))
(define (render-js-lines ps)
  (append (list "\"use strict\";"
                 "// generated by cordis-edsl; do not edit"
                 "const { I, payload, prim } = require(\"../../runtime/rt.js\");")
           ;; 用到宿主端口的插件: 加载宿主的端口声明 (runtime/<宿主>.js)
           (for/list ([h (sort (remove-duplicates (filter values (map plugin-host ps))) string<?)])
             (format "require(\"../../runtime/~a.js\");" h))
           (list "")
           (append-map render-js-plugin ps)
           (list (format "module.exports = { ~a };"
                         (string-join (map (λ (p) (js-ident (plugin-name p))) ps) ", "))
                 "")))

;; 带 source map 的 JS: 交回 (values JS 文本 map 的 JSON 文本). file 是 JS 的文件名 (map 的 file 字段与 JS 末尾的
;; sourceMappingURL 都按它), rel 把源文件的完整路径变成相对 map 所在目录的路径. 每个带位置的生成行一个段:
;; 生成列是行首的缩进, 指向语句的行与列 (v3 的 mappings, 行从 0 计).
(define (render-js-module/map ps file rel)
  (define lines (render-js-lines ps))
  (define sources '())
  (define (src-index s)
    (or (index-of sources s) (begin (set! sources (append sources (list s))) (sub1 (length sources)))))
  (define prev (vector 0 0 0)) ; 源文件序号, 源行, 源列 (跨行累计的差分基准)
  (define mappings
    (string-join
     (for/list ([l lines])
       (define loc (hash-ref line-locs l #f))
       (cond
         [(not loc) ""]
         [else
          (define si (src-index (rel (car loc))))
          (define sl (sub1 (cadr loc))) (define sc (caddr loc))
          (define gc (- (string-length l) (string-length (string-trim l #:right? #f))))
          (define seg (string-append (vlq gc) (vlq (- si (vector-ref prev 0))) (vlq (- sl (vector-ref prev 1)))
                                     (vlq (- sc (vector-ref prev 2)))))
          (vector-set! prev 0 si) (vector-set! prev 1 sl) (vector-set! prev 2 sc)
          seg]))
     ";"))
  (define url (format "//# sourceMappingURL=~a.map" file))
  ;; 最后一个元素是 "" (文件以换行结束): sourceMappingURL 放在它之前, 文件仍以换行结束
  (values (string-join (append (drop-right lines 1) (list url "")) "\n")
          (format "{\"version\":3,\"file\":~a,\"sources\":[~a],\"names\":[],\"mappings\":~a}\n"
                  (json-str file) (string-join (map json-str sources) ",") (json-str mappings))))

;; base64 VLQ (source map v3)
(define b64 "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/")
(define (vlq n)
  (let loop ([v (if (< n 0) (add1 (* 2 (- n))) (* 2 n))] [acc '()])
    (define digit (bitwise-and v 31))
    (define rest (arithmetic-shift v -5))
    (define d (if (> rest 0) (bitwise-ior digit 32) digit))
    (define acc* (cons (string-ref b64 d) acc))
    (if (> rest 0) (loop rest acc*) (list->string (reverse acc*)))))

;;; ------------------------------------------------------------------
;;; 解释 3: 静态分析. repr = 路径的列表; 路径 = 事件列表, 以 'done 或 'fail 结尾.
;;; 语言中没有递归, 所以路径有限 (有界由构造保证), 这里只是把它们列出来.
(define (prefix ev ps) (for/list ([p ps]) (cons ev p)))
(define ana-sym
  (sym (λ () '((done)))
       (λ (m) '((fail)))
       (λ (k κ) (prefix `(read ,k) (κ 'sym)))
       ;; read? 的值记下键名: (if (present? x) ...) 的 then 分支开头记一个 (present k) 事件, 之后在那条路径上
       ;; 可以 put 到可选键 k (演算的可选依赖: 在场的可选键进入视图, 程序可以对它操作, Ext/Optional.v)
       (λ (k κ) (prefix `(read? ,k) (κ `(opt ,k))))
       ;; 外部读取: 回答取符号值 (对任意世界), 另加一条拒绝即失败的路径 (Async.unfold 把拒绝读成 PFail)
       ;; 持续的外部读取记下请求 (I3 的检查看它, 见 analyze 的 live-check!)
       (λ (e κ [w #f]) (let ([ev (if w `(observe ,e) '(ext))]) (append (prefix ev (κ 'sym)) (list (list ev 'fail)))))
       (λ (k e p) (prefix `(put ,k ,e) p))
       (λ (k e p) (prefix `(provide ,k) p))
       ;; mount 在分析里记作 (mount c): 秩、报告行里的 spawn= 与 spawn 一样算; 链接期的 kSub 与私有依赖不经它 (见 link-check)
       (λ (c p [m #f]) (prefix `(,(if m 'mount 'spawn) ,(plugin-name c)) p))
       (λ (ev κ p sc) (prefix `(on ,ev ,(κ 'sym) ,(if sc (caddr sc) '())) p))
       (λ (ev e p) (prefix `(emit ,ev) p))
       ;; 条目键是子 fiber 的依赖, 不是插件声明的键: 不查声明, 只记下这一步
       (λ (κ) (prefix '(entry) (κ 'sym)))
       (λ (κ) (prefix '(data) (κ 'sym)))
       (λ (e p) (prefix `(update-data ,(if (and (pair? e) (eq? (car e) 'record)) (map car (cdr e)) '())) p))
       (λ (path args κ) (prefix `(resource ,path) (κ 'sym)))
       (λ (c a b) (if (and (pair? c) (eq? (car c) 'present)) (append (prefix c a) b) (append a b)))
       (λ (a b) (append* (for/list ([pa a])
                           (if (eq? (last pa) 'done)
                               (for/list ([pb b]) (append (drop-right pa 1) pb))
                               (list pa)))))
       ;; try: 主体与 handler 的路径都列出 (主体失败的路径也查声明), 开头记一个 (try)
       (λ (a b) (prefix '(try) (append a b)))
       ;; 有界循环: 值不是列表的失败路径, 零次, 每条到末尾的体路径重复 n 次 (循环里 provide 于是被"提供两次"查到), 体里失败的照原样
       (λ (e n κ) (append '((fail) (done))
                          (for/list ([pb (κ 'sym)])
                            (if (eq? (last pb) 'done)
                                (append (append* (for/list ([_ n]) (drop-right pb 1))) '(done))
                                pb))))
       ;; par: 各分支的路径依次接起来 (检查只看一条路径上有什么, 不看次序), 开头记一个 (par 分支里写了的 try、await) (同 OCaml 版)
       (λ (bs) (let* ([has (λ (tag) (for*/or ([b bs] [pb b]) (for/or ([ev pb]) (and (pair? ev) (eq? (car ev) tag)))))]
                      [bad (append (if (has 'try) '("try") '()) (if (has 'await) '("await") '()))]
                      [seq2 (λ (a b) (append* (for/list ([pa a])
                                                (if (eq? (last pa) 'done)
                                                    (for/list ([pb b]) (append (drop-right pa 1) pb))
                                                    (list pa)))))])
                 (prefix `(par ,@bad) (for/fold ([acc '((done))]) ([b bs]) (seq2 acc b)))))
       (λ (k κ) (prefix `(await ,k) (κ 'sym)))
       ;; 值: 字面量、record 与 list 保留结构 (链接期看贡献的 name、public、prio 与守卫 when), 其余是不透明的 'sym
       (λ (v) `(lit ,v)) (λ (e f) 'sym) (λ (kvs) `(record ,@kvs)) (λ (es) `(list ,@es))
       (λ (e) (if (and (pair? e) (eq? (car e) 'opt)) `(present ,(cadr e)) 'sym))
       (λ (path args) 'sym) (λ (a b) 'sym) (λ (a) 'sym)))

;; 返回 (values 报告行 错误列表 spawn的名字)
(define (analyze p)
  (define paths (run-under ana-sym p))
  (define inj (append (plugin-inject p) (plugin-local p))) (define opt (plugin-optional p)) (define prv (plugin-provide p))
  (define errors '())
  (define (err! fmt . xs) (set! errors (cons (apply format fmt xs) errors)))
  (define seen (make-hash)) ; 种类 -> 键集合
  (define (see! kind k) (hash-update! seen kind (λ (s) (cons k s)) '()))
  ;; 走一条路径 (反应中的路径 reacting? = #t)
  ;; scoped: 当前反应的作用域端口 (可以 put, 不必声明)
  ;; 启动路径上, 对自己提供的键 (不是依赖) 的读写要在同一路径上的 provide 之后 (theories/ProvCheck.v 的 ProvOK:
  ;; 否则演算以 EUnresolved 失败). 反应在 Active 之后运行, 自己的键都已提供, 不查.
  ;; put 到可选键 k 只能在同一路径上先有 (present k) 之后 (那个分支里 k 在场; 缺席时演算以 EUnresolved 失败)
  (define (walk path reacting? [scoped '()])
    (define provided '())
    (define present '())
    (define (own! k)
      (when (and (not reacting?) (member k prv) (not (member k inj)) (not (member k provided)))
        (err! "use of ~a before provide" k)))
    (for ([ev path] #:unless (symbol? ev))
      (case (car ev)
        [(read) (see! 'read (cadr ev)) (own! (cadr ev))
                (unless (member (cadr ev) (append inj prv)) (err! "undeclared key ~a" (cadr ev)))]
        [(read?) (see! 'read? (cadr ev))
                 (unless (member (cadr ev) opt) (err! "undeclared optional key ~a" (cadr ev)))]
        ;; 加载中途等待 (edsl/FREER.md 26): 等的是可选键
        [(await) (see! 'read? (cadr ev))
                 (unless (member (cadr ev) opt) (err! "undeclared optional key ~a" (cadr ev)))]
        [(present) (set! present (cons (cadr ev) present))]
        [(put) (see! 'put (cadr ev)) (own! (cadr ev))
               (cond [(member (cadr ev) (append inj prv scoped)) (void)]
                     [(member (cadr ev) opt)
                      (unless (member (cadr ev) present) (err! "put to optional key ~a outside a presence test" (cadr ev)))]
                     [else (err! "undeclared key ~a" (cadr ev))])]
        [(provide) (see! 'provide (cadr ev))
                   (set! provided (cons (cadr ev) provided))
                   (when reacting? (err! "provide in reaction ~a" (cadr ev)))
                   (unless (member (cadr ev) prv) (err! "undeclared provide ~a" (cadr ev)))]
        [(spawn mount) (see! 'spawn (cadr ev))]
        ;; 局部 catch (edsl/FREER.md 22): 哪里都能写 (Ext/Catch.v 2026-12-27 起, rt.js 与 fork 在提供者、反应、spawn 过的插件里都接)
        [(try) (void)]
        ;; 并发 (edsl/FREER.md 25): rt.js 与 fork 的包在每个 fiber 上交错 (提供者、反应都可以写); 分支里的 try、await 是程序失败
        [(par) (for ([f (cdr ev)]) (err! "~a inside a par branch" f))]
        [(resource entry emit) (void)]
        ;; 持久数据 (edsl/PERSIST.md): 读要有声明; 写只在反应里 (写即重载, 启动程序里写会自己重启自己), 字段要声明过
        [(data) (unless (plugin-data p) (err! "data without a data declaration"))]
        [(update-data)
         (unless reacting? (err! "update-data outside a reaction"))
         (define d (plugin-data p))
         (cond [(not d) (err! "update-data without a data declaration")]
               [(list? d) (for ([f (cadr ev)] #:unless (assoc f d)) (err! "update-data of undeclared field ~a" f))])]
        [(on) (for ([h (caddr ev)]) (walk h #t (cadddr ev)))])))
  (for ([path paths]) (walk path #f))
  ;; I3 不自反馈 (edsl/REFERENCE.md 3.1): #:live 地读工具表的 fiber, 回答不能含它自己与它的反应往 tools 登记的工具,
  ;; 否则每次重载撤回又登记, 回答一变再变, 永不停. 名字或前缀不是字面量、看不出是否排除在外的也拒绝 (同 OCaml 版).
  ;; 世界的别的种类 (文件、设置、资源) 程序语句写不进去, 只有载荷能, 那是相对保证 (第 6 节)
  (define (fld r f) (and (pair? r) (eq? (car r) 'record) (let ([kv (assoc f (cdr r))]) (and kv (cdr kv)))))
  (define (lit v) (and (pair? v) (eq? (car v) 'lit) (cadr v)))
  (define (tool-names ps)
    (append* (for*/list ([pa ps] [ev pa] #:unless (symbol? ev))
               (case (car ev)
                 [(put) (cond [(not (equal? (cadr ev) "tools")) '()]
                              [(and (pair? (caddr ev)) (eq? (car (caddr ev)) 'record))
                               (let ([n (fld (caddr ev) "name")]) (if n (list n) '()))]
                              [else (list 'sym)])]
                 [(on) (tool-names (caddr ev))]
                 [else '()]))))
  (define (live-check! ps)
    (define ns (tool-names ps))
    (for* ([pa ps] [ev pa] #:when (and (pair? ev) (eq? (car ev) 'observe) (equal? (lit (fld (cadr ev) "kind")) "tools")))
      (define pf (fld (cadr ev) "prefix"))
      (for ([n ns])
        (define s (lit n))
        (cond [(or (not (string? s)) (and pf (not (string? (lit pf)))))
               (err! "live read of tools: cannot tell whether own tools are excluded")]
              [(or (not pf) (string-prefix? s (lit pf))) (err! "live read of tools covers own tool ~a" s)])))
    (for* ([pa ps] [ev pa] #:when (and (pair? ev) (eq? (car ev) 'on))) (live-check! (caddr ev))))
  (live-check! paths)
  ;; 完整提供: 每条到达 done 的路径恰好提供每个声明的键一次
  (for ([path paths] #:when (eq? (last path) 'done))
    (define provided (for/list ([ev path] #:when (and (pair? ev) (eq? (car ev) 'provide))) (cadr ev)))
    (for ([k prv])
      (define n (count (λ (x) (equal? x k)) provided))
      (cond [(= n 0) (err! "a path to done misses provide ~a" k)]
            [(> n 1) (err! "a path to done provides ~a twice" k)])))
  (define errs (sort (remove-duplicates errors) string<?))
  (define (keys kind) (sort (remove-duplicates (hash-ref seen kind '())) string<?))
  (define (lst kind) (string-append "(" (string-join (keys kind) " ") ")"))
  (define line
    (format "~a: paths=~a maxlen=~a read=~a read?=~a put=~a provide=~a spawn=~a ~a"
            (plugin-name p) (length paths)
            (apply max (map (λ (pa) (sub1 (count (λ (ev) (not (and (pair? ev) (eq? (car ev) 'present)))) pa))) paths))
            (lst 'read) (lst 'read?) (lst 'put) (lst 'provide) (lst 'spawn)
            (if (null? errs) "OK" (string-append "ERRORS: " (string-join errs "; ")))))
  (values line errs (keys 'spawn)))

;; 插件的 spawn 边与 mount 边 (各自排序去重; 同一个子插件可以两样都有)
(define (edges p)
  (define sp '()) (define mt '())
  (define (walk path)
    (for ([ev path] #:unless (symbol? ev))
      (case (car ev)
        [(spawn) (set! sp (cons (cadr ev) sp))]
        [(mount) (set! mt (cons (cadr ev) mt))]
        [(on) (for-each walk (caddr ev))])))
  (for-each walk (run-under ana-sym p))
  (values (sort (remove-duplicates sp) string<?) (sort (remove-duplicates mt) string<?)))

;;; ------------------------------------------------------------------
;;; 链接期 (键卫生, edsl/PROTOTYPE.md 10.18):
;;; - 有秩: 依赖与 spawn 无环. 名字带来的边只有"导出者 -> 依赖这个导出名的插件"; 私有依赖只能指向祖先, 秩由
;;;   spawn 边给出 (keys/theories/ScopedLexicalRank.v: 只按原始名字匹配会在同名私有提供者分属不同分支时造出假环);
;;; - 私有依赖有祖先: 每条 spawn 路径上都有祖先私有地提供它 (keys/DESIGN.md 1.4);
;;; - kSub: 子插件依赖的导出名 (端口除外), 父插件也要声明 (keys/theories/ScopedSpawn.v);
;;; - 导出名有多个导出者时列出来作为诊断: 冲突是值, 按优先级选, 最高优先级并列时谁都不生效.
;;; - 带谓词的贡献经过否定成环时列出来作为诊断 (edsl/PROTOTYPE.md 10.51): 读这些名字得 unstratified, 是值, 不让谁失败.
;;; - 私有名的贡献, 条件提到公开名时列出来作为诊断 (edsl/PROTOTYPE.md 10.52, CONTRIB.md 第 4 节的 GuardsOwn).
(define (link-check ps)
  (define by-name (for/hash ([p ps]) (values (plugin-name p) p)))
  (define spawns (for/hash ([p ps]) (let-values ([(l e s) (analyze p)]) (values (plugin-name p) s))))
  ;; 挂进作用域实例上下文的边 (mount, edsl/PROTOTYPE.md 10.59) 与普通 spawn 的边分开: 挂进去的子插件是那个上下文的插件,
  ;; 不继承父插件的选择 (kSub 不经 mount 边), 祖先的私有提供也不在那个上下文里 (经 mount 到达的私有依赖没有祖先)
  (define-values (plain mounts)
    (for/fold ([pl (hash)] [mt (hash)]) ([p ps])
      (define-values (a b) (edges p))
      (values (hash-set pl (plugin-name p) a) (hash-set mt (plugin-name p) b))))
  (define (exported p) (map car (plugin-exports p)))
  (define (private p) (filter (λ (k) (not (member k (exported p)))) (plugin-provide p)))
  (define (globals q) (filter (λ (k) (not (member k (plugin-ports q)))) (append (plugin-inject q) (plugin-optional q))))
  ;; c -> c' 当 c 导出 c' 依赖 (含可选依赖) 的名字, 或 c 可能 spawn c'
  (define (succ p)
    (sort (remove-duplicates
           (append (for/list ([q ps]
                              #:when (for/or ([k (exported p)]) (member k (globals q))))
                     (plugin-name q))
                   (hash-ref spawns (plugin-name p))))
          string<?))
  (define (parents q) (sort (for/list ([p ps] #:when (member (plugin-name q) (hash-ref spawns (plugin-name p))))
                              (plugin-name p))
                            string<?))
  ;; 私有依赖 x 在 q 的每条 spawn 路径上都有祖先私有地提供 (seen 防环; 环由秩检查报)
  (define (local-ok? q x [seen '()])
    (define ps* (parents q))
    (and (pair? ps*)
         (for/and ([pn ps*])
           (define p (hash-ref by-name pn))
           (and (not (member (plugin-name q) (hash-ref mounts pn)))
                (or (member x (private p))
                    (and (not (member pn seen)) (local-ok? p x (cons pn seen))))))))
  (define local-errors
    (for*/list ([q (sort ps string<? #:key plugin-name)] [x (plugin-local q)] #:unless (local-ok? q x))
      (format "local ~a of ~a: not provided privately by an ancestor on every spawn path" x (plugin-name q))))
  ;; spawn 了这个平台上没有生成的插件 (它的 #:platform 不含这个平台)
  (define absent-errors
    (for*/list ([p (sort ps string<? #:key plugin-name)]
                [cn (hash-ref spawns (plugin-name p))]
                #:unless (hash-ref by-name cn #f))
      (format "spawn ~a of ~a: not generated for this platform" cn (plugin-name p))))
  (define ksub-errors
    (for*/list ([p (sort ps string<? #:key plugin-name)]
                [cn (hash-ref plain (plugin-name p))]
                #:when (hash-ref by-name cn #f)
                [x (globals (hash-ref by-name cn))]
                #:unless (member x (append (plugin-inject p) (plugin-optional p))))
      (format "ksub ~a: parent ~a does not declare exported ~a" cn (plugin-name p) x)))
  (define rank (make-hash))
  (define cycle #f)
  (define (visit n stack)
    (cond [(member n stack)
           (unless cycle
             (set! cycle (append (list n) (reverse (takef stack (λ (m) (not (equal? m n))))) (list n))))
           0]
          [(hash-ref rank n #f)]
          [else
           ;; 这个平台上没有生成的插件 (被 spawn 却不在 ps 中) 秩为 0, 由 absent-errors 报错; 同 OCaml 版
           (define r (for/fold ([r 0]) ([m (let ([p (hash-ref by-name n #f)]) (if p (succ p) '()))])
                       (max r (add1 (visit m (cons n stack))))))
           (hash-set! rank n r) r]))
  ;; 高度 h = 到最远后继的距离; 秩取 H - h, 于是 c ≺ c' 蕴涵 rank c < rank c'
  (for ([p ps]) (visit (plugin-name p) '()))
  (define H (apply max 0 (hash-values rank)))
  (define shared
    (for*/list ([k (sort (remove-duplicates (append-map exported ps)) string<?)]
                [owners (in-value (sort (for/list ([p ps] #:when (member k (exported p)))
                                          (cons (plugin-name p) (cdr (assoc k (plugin-exports p)))))
                                        string<? #:key car))]
                #:when (> (length owners) 1))
      (define top (apply max (map cdr owners)))
      (format "export ~a: ~a~a" k
              (string-join (for/list ([o owners]) (format "~a ~a" (car o) (cdr o))) ", ")
              (if (> (count (λ (o) (= (cdr o) top)) owners) 1) " (tie at top priority)" ""))))
  ;; 贡献键 (edsl/PROTOTYPE.md 10.19): 同一个公开名有多个插件贡献时列出来作为诊断 (冲突是值, 按优先级解析).
  ;; 只看 put 的值写成 record 字面量、name 是字面量的; prio 不是字面量的记作 ?. 端口与作用域端口不是 EDSL 键.
  (define (contribs p)
    (define out '())
    (define (walk path scoped)
      (for ([ev path] #:unless (symbol? ev))
        (case (car ev)
          [(put)
           (define k (cadr ev)) (define e (caddr ev))
           (when (and (pair? e) (eq? (car e) 'record)
                      (not (member k (plugin-ports p))) (not (member k scoped)))
             (define (lit f) (let ([kv (assoc f (cdr e))]) (and kv (pair? (cdr kv)) (eq? (cadr kv) 'lit) (caddr kv))))
             (define has? (λ (f) (assoc f (cdr e))))
             (define nm (lit "name"))
             (when (and (string? nm) (eq? (lit "public") #t))
               (define pr (cond [(not (has? "prio")) 0] [(exact-integer? (lit "prio")) (lit "prio")] [else #f]))
               (set! out (cons (list k nm pr) out))))]
          [(on) (for ([h (caddr ev)]) (walk h (cadddr ev)))])))
    (for ([path (run-under ana-sym p)]) (walk path '()))
    (remove-duplicates out))
  (define all-contribs (for*/list ([p ps] [c (contribs p)]) (cons (plugin-name p) c)))
  (define public-shared
    (for*/list ([kn (sort (remove-duplicates (map (λ (c) (list (cadr c) (caddr c))) all-contribs))
                          (λ (a b) (or (string<? (car a) (car b))
                                       (and (string=? (car a) (car b)) (string<? (cadr a) (cadr b))))))]
                [owners (in-value (sort (remove-duplicates
                                         (for/list ([c all-contribs] #:when (equal? (list (cadr c) (caddr c)) kn))
                                           (cons (car c) (cadddr c))))
                                        (λ (a b) (string<? (format "~a ~a" (car a) (cdr a)) (format "~a ~a" (car b) (cdr b))))))]
                #:when (> (length (remove-duplicates (map car owners))) 1))
      (define known (filter values (map cdr owners)))
      (define top (if (null? known) #f (apply max known)))
      (format "contrib ~a ~a (public): ~a~a" (car kn) (cadr kn)
              (string-join (for/list ([o owners]) (format "~a ~a" (car o) (or (cdr o) "?"))) ", ")
              (if (and top (= (length known) (length owners)) (> (count (λ (n) (= n top)) known) 1))
                  " (tie at top priority)" ""))))
  (append
   (if cycle
       (list (format "cycle: ~a" (string-join cycle " -> ")))
       (for/list ([n (sort (hash-keys rank) string<?)])
         (format "rank ~a = ~a" n (- H (hash-ref rank n)))))
   local-errors absent-errors ksub-errors shared public-shared (unstratified ps) (guard-public ps)))

;;; ------------------------------------------------------------------
;;; 经过否定的环 (edsl/PROTOTYPE.md 10.51, 10.33). 与 runtime/rt.js 的 effective 同一个算法, 只是多重集取程序里静态可见的
;;; 全部贡献 (每个 put 位置一份): 贡献键 k 上, 节点是公开名 "x", 或私有名 "x (in 插件)" (私有名的守卫只看本标记,
;;; 静态的标记取插件名); 一份贡献的节点依赖它守卫里的各个原子, 奇数个 not 之下是负边. 秩封顶 N = 节点数 + 1, 到顶
;;; 的节点是坏的. 只看写成字面量的 name、public 与 when; 守卫有一处不是字面量的贡献当作没有原子 (只会少报, 不会多报).
;;; 有坏节点的键, 每个见证环报一行: 经过负边的环, 环上节点的贡献者, 以及依赖这个环的别的坏节点. 见证环这样挑: 负边
;;; 按 (起点, 终点) 的名字排序, 起点是坏节点、还不在已报的环上、终点能走回起点的, 取终点到起点的最短路 (BFS, 邻接按
;;; 名字的次序); 两版前端照同一个次序, 报出的环相同.

;; 分析值 -> 守卫: 'true | (has 名字 公开?) | (not g) | (and g ...) | (or g ...); 不是字面量时 #f
(define (guard-of v)
  (define (lit? x pred) (and (pair? x) (eq? (car x) 'lit) (pred (cadr x))))
  (cond
    [(lit? v (λ (b) (eq? b #t))) 'true]
    [(lit? v string?) (list 'has (cadr v) #t)]
    [(and (pair? v) (eq? (car v) 'record))
     (define kvs (cdr v))
     (define ks (map car kvs))
     (define (f k) (cdr (assoc k kvs)))
     (cond
       [(member "has" ks)
        (and (lit? (f "has") string?)
             (andmap (λ (k) (member k '("has" "public"))) ks)
             (or (not (member "public" ks)) (lit? (f "public") boolean?))
             (list 'has (cadr (f "has")) (if (member "public" ks) (cadr (f "public")) #t)))]
       [(equal? ks '("not")) (let ([g (guard-of (f "not"))]) (and g (list 'not g)))]
       [(or (equal? ks '("all")) (equal? ks '("any")))
        (define l (f (car ks)))
        (and (pair? l) (eq? (car l) 'list)
             (let ([gs (map guard-of (cdr l))])
               (and (andmap values gs) (cons (if (equal? ks '("all")) 'and 'or) gs))))]
       [else #f])]
    [else #f]))

;; 守卫 -> 原子 ((节点 负?) ...), 节点按贡献者 p 取私有名
(define (guard-atoms g p [neg #f])
  (cond
    [(not g) '()]
    [(eq? g 'true) '()]
    [(eq? (car g) 'has) (list (list (if (caddr g) (cadr g) (format "~a (in ~a)" (cadr g) p)) neg))]
    [(eq? (car g) 'not) (guard-atoms (cadr g) p (not neg))]
    [else (append-map (λ (h) (guard-atoms h p neg)) (cdr g))]))

(define (unstratified ps)
  (define cs (remove-duplicates (map (λ (c) (take c 4)) (static-contribs ps))))
  (for*/list ([k (sort (remove-duplicates (map car cs)) string<?)]
              [line (unstratified-key k (filter (λ (c) (equal? (car c) k)) cs))])
    line))

;; 守卫里的公开名
(define (guard-public-names g)
  (cond
    [(or (not g) (eq? g 'true)) '()]
    [(eq? (car g) 'has) (if (caddr g) (list (cadr g)) '())]
    [(eq? (car g) 'not) (guard-public-names (cadr g))]
    [else (append-map guard-public-names (cdr g))]))

;; 私有名的条件只提私有名 (CONTRIB.md 第 4 节的 GuardsOwn, theories/Ext/GHygiene.v): 否则这个私有名的取值随别的插件往
;; 那个公开名登记而变. 每个 (键, 私有节点) 报一行, 列出条件提到的公开名; 只看写成字面量的守卫, 与 unstratified 相同.
(define (guard-public ps)
  (define cs (filter (λ (c) (and (list-ref c 5) (pair? (list-ref c 4)))) (static-contribs ps)))
  (define kns (sort (remove-duplicates (map (λ (c) (list (car c) (cadr c))) cs))
                    (λ (a b) (or (string<? (car a) (car b)) (and (string=? (car a) (car b)) (string<? (cadr a) (cadr b)))))))
  (for/list ([kn kns])
    (define names (sort (remove-duplicates (append-map (λ (c) (list-ref c 4))
                                                       (filter (λ (c) (equal? (list (car c) (cadr c)) kn)) cs)))
                        string<?))
    (format "guard-public ~a: ~a has ~a" (car kn) (cadr kn) (string-join names ", "))))

;; 静态可见的贡献: (键 节点 插件 原子 守卫里的公开名 私有?)
(define (static-contribs ps)
    (remove-duplicates
     (for*/list ([p ps]
                 [c (let ([out '()])
                      (define (walk path scoped)
                        (for ([ev path] #:unless (symbol? ev))
                          (case (car ev)
                            [(put)
                             (define k (cadr ev)) (define e (caddr ev))
                             (when (and (pair? e) (eq? (car e) 'record)
                                        (not (member k (plugin-ports p))) (not (member k scoped)))
                               (define kvs (cdr e))
                               (define (fld f) (let ([kv (assoc f kvs)]) (and kv (cdr kv))))
                               (define nm (fld "name")) (define pb (fld "public")) (define w (fld "when"))
                               (when (and (pair? nm) (eq? (car nm) 'lit) (string? (cadr nm))
                                          (or (not pb) (and (pair? pb) (eq? (car pb) 'lit) (boolean? (cadr pb)))))
                                 (define pub (and pb (cadr pb)))
                                 (define node (if pub (cadr nm) (format "~a (in ~a)" (cadr nm) (plugin-name p))))
                                 (define g (and w (guard-of w)))
                                 (define atoms (if w (guard-atoms g (plugin-name p)) '()))
                                 (set! out (cons (list k node (plugin-name p) atoms
                                                       (sort (remove-duplicates (guard-public-names g)) string<?) (not pub))
                                                 out))))]
                            [(on) (for ([h (caddr ev)]) (walk h (cadddr ev)))])))
                      (for ([path (run-under ana-sym p)]) (walk path '()))
                      out)])
       c)))

(define (unstratified-key k cs)
  (define nodes (sort (remove-duplicates (append (map cadr cs) (map car (append-map cadddr cs)))) string<?))
  (define N (add1 (length nodes)))
  (define (rank-of r n) (hash-ref r n 0))
  (define rank
    (let loop ([r (hash)])
      (define r2
        (for/fold ([r2 (hash)]) ([c cs])
          (hash-set r2 (cadr c)
                    (min N (for/fold ([m (rank-of r2 (cadr c))]) ([a (cadddr c)])
                             (max m (+ (rank-of r (car a)) (if (cadr a) 1 0))))))))
      (if (for/and ([n nodes]) (= (rank-of r n) (rank-of r2 n))) r2 (loop r2))))
  (define bad (filter (λ (n) (= (rank-of rank n) N)) nodes))
  ;; 边 (u v 负?), 去重; 邻接按节点名排序
  (define edges (remove-duplicates (for*/list ([c cs] [a (cadddr c)]) (list (cadr c) (car a) (cadr a)))))
  (define (succ u) (sort (remove-duplicates (for/list ([e edges] #:when (equal? (car e) u)) (cadr e))) string<?))
  (define (neg? u v) (and (member (list u v #t) edges) #t))
  ;; 从 v 到 u 的最短路 (BFS, 邻接按名字的次序), 没有即 #f
  (define (path v u)
    (let loop ([frontier (list v)] [parent (hash v #f)])
      (cond
        [(hash-has-key? parent u)
         (let back ([n u] [acc '()]) (if n (back (hash-ref parent n) (cons n acc)) acc))]
        [(null? frontier) #f]
        [else
         (define-values (next parent*)
           (for*/fold ([next '()] [par parent]) ([n frontier] [m (succ n)] #:unless (hash-has-key? par m))
             (values (cons m next) (hash-set par m n))))
         (loop (reverse next) parent*)])))
  (define negs (sort (filter caddr edges)
                     (λ (a b) (or (string<? (car a) (car b)) (and (string=? (car a) (car b)) (string<? (cadr a) (cadr b)))))))
  ;; 见证环, 依次挑
  (define cycles
    (for/fold ([acc '()] #:result (reverse acc)) ([e negs])
      (define covered (append* acc))
      (define pa (and (member (car e) bad) (not (member (car e) covered)) (path (cadr e) (car e))))
      (if pa (cons (cons (car e) pa) acc) acc)))
  (define covered (remove-duplicates (append* cycles)))
  (define (reaches? n targets) (let ([pa (for/or ([t targets]) (path n t))]) (and pa #t)))
  (for/list ([cyc cycles])
    (define on-cycle (remove-duplicates cyc))
    (define shown
      (apply string-append (car cyc)
             (for/list ([a cyc] [b (cdr cyc)]) (format "~a~a" (if (neg? a b) " -not-> " " -> ") b))))
    (define by (sort (remove-duplicates (for/list ([c cs] #:when (member (cadr c) on-cycle)) (caddr c))) string<?))
    (define also (filter (λ (n) (and (not (member n covered)) (reaches? n on-cycle))) bad))
    (format "unstratified ~a: ~a (by ~a)~a" k shown (string-join by ", ")
            (if (null? also) "" (format " (also: ~a)" (string-join also ", "))))))
