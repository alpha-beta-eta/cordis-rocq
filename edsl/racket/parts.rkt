#lang racket/base
;;; parts.rkt —— 依赖块 part 的展开 (edsl/PARTS.md 第 2 节). 语法糖: 展开成私有键、provide、spawn 与另一个插件, 三个解释
;;; (sym.rkt) 与链接期检查看到的都是展开以后的程序, 不认识 part.
;;;
;;; 展开以整个插件为单位 (外层头部加键, 另生成插件, 别的分支上补 provide), 所以不在宏里做. 模块末尾 (lang.rkt 的
;;; finish-plugins) 对每个插件:
;;;   1. 物化: 在 reify-sym 下运行程序体, 得到一阶的项 (下面的文法). 变量是编号, 不再是宿主语言的闭包;
;;;   2. 展开: 在项上求块的自由变量 (捕获), 代入, 补 provide;
;;;   3. 解释回去: 新的程序体对着项调用签名的方法, 当时的 current-sym 是哪个解释就得到哪个的 repr.
;;; 没有块的插件原样不动.
;;;
;;; 项:
;;;   t  ::= (done) | (fail 消息) | (bind op 变量号 t) | (step op t) | (on 事件|#f 变量号 sc t t)
;;;        | (if e t t) | (seq t t) | (try t t) | (loop e 上界 变量号 t) | (par (t ...)) | (at 位置 t)
;;;        | (part block t t)                                      ; 只在展开之前有
;;;   op ::= (read 键) | (read? 键) | (await 键) | (entry) | (data) | (ext e 持续?) | (resource 路径 (e ...))   ; bind
;;;        | (put 键 e) | (provide 键 e) | (spawn 插件 挂载?) | (emit 事件 e) | (update-data e)                 ; step
;;;   sc ::= #f | (作用域名 e|#f (端口 ...))
;;;   e  ::= (var 变量号 名字|#f) | (lit 值) | (field e 字段) | (record ((字段 . e) ...)) | (list (e ...))
;;;        | (present e) | (js 路径 (e ...)) | (eq e e) | (not e)
;;; 变量号在一个插件里唯一, 所以代入不必改名. 名字是使用处写的那个, 只用来给捕获的字段命名.

(require racket/match racket/list racket/path racket/string "sym.rkt")
(provide part/r var/r complete-parts roundtrip-body)

;; name: 块名 (字符串, 不带外层); inject、optional、ports: 字符串列表; loc: 源码位置或 #f
(struct block (name inject optional ports loc))

;;; ------------------------------------------------------------------
;;; 1. 物化
(define counter (make-parameter #f))   ; box: 下一个变量号
(define saw-part (make-parameter #f))  ; box: 见到过块
(define (fresh!) (define b (counter)) (set-box! b (add1 (unbox b))) (unbox b))
(define (binder op) (λ (κ) (define x (fresh!)) `(bind ,op ,x ,(κ `(var ,x #f)))))

(define reify-sym
  (sym (λ () '(done))
       (λ (m) `(fail ,m))
       (λ (k κ) ((binder `(read ,k)) κ))
       (λ (k κ) ((binder `(read? ,k)) κ))
       (λ (e κ [w #f]) ((binder `(ext ,e ,w)) κ))
       (λ (k e p) `(step (put ,k ,e) ,p))
       (λ (k e p) `(step (provide ,k ,e) ,p))
       (λ (c p [m #f]) `(step (spawn ,c ,m) ,p))
       (λ (ev κ p sc)
         (define x (fresh!)) (define v `(var ,x #f))
         `(on ,ev ,x ,(and sc (list (car sc) (and (cadr sc) ((cadr sc) v)) (caddr sc))) ,(κ v) ,p))
       (λ (ev e p) `(step (emit ,ev ,e) ,p))
       (λ (κ) ((binder '(entry)) κ))
       (λ (κ) ((binder '(data)) κ))
       (λ (e p) `(step (update-data ,e) ,p))
       (λ (path args κ) ((binder `(resource ,path ,args)) κ))
       (λ (c a b) `(if ,c ,a ,b))
       (λ (a b) `(seq ,a ,b))
       (λ (a b) `(try ,a ,b))
       (λ (e n κ) (define x (fresh!)) `(loop ,e ,n ,x ,(κ `(var ,x #f))))
       (λ (bs) `(par ,bs))
       (λ (k κ) ((binder `(await ,k)) κ))
       (λ (v) `(lit ,v)) (λ (e f) `(field ,e ,f)) (λ (kvs) `(record ,kvs)) (λ (es) `(list ,es))
       (λ (e) `(present ,e)) (λ (path args) `(js ,path ,args)) (λ (a b) `(eq ,a ,b)) (λ (a) `(not ,a))))

;; 块. body 是 (-> repr); lang.rkt 的 stmts 用它
(define (part/r name inject optional ports loc body rest)
  (unless (eq? (current-sym) reify-sym) (error 'part "块没有展开就交给了解释 (插件 ~a)" name))
  (set-box! (saw-part) #t)
  `(part ,(block name inject optional ports loc) ,(body) ,rest))

;; 变量的使用: 物化时记下使用处写的名字, 别的解释原样交回
(define (var/r hint v)
  (if (eq? (current-sym) reify-sym)
      (match v [`(var ,n ,_) `(var ,n ,hint)])
      v))

;; -> (下一个变量号 . 项), 或 #f (没有块; always? 为真时照样交回)
(define (reify p [always? #f])
  (parameterize ([current-sym reify-sym] [counter (box 0)] [saw-part (box #f)]
                 [current-at (λ (loc r) `(at ,loc ,r))])
    (define t ((plugin-body p)))
    (and (or always? (unbox (saw-part))) (cons (unbox (counter)) t))))

;;; ------------------------------------------------------------------
;;; 对项里的每个变量用 f (名字也在, 所以求自由变量与代入都用它)
(define (map-expr f e)
  (define (go e)
    (match e
      [`(var ,_ ,_) (f e)]
      [`(lit ,_) e]
      [`(field ,a ,k) `(field ,(go a) ,k)]
      [`(record ,kvs) `(record ,(for/list ([kv kvs]) (cons (car kv) (go (cdr kv)))))]
      [`(list ,es) `(list ,(map go es))]
      [`(present ,a) `(present ,(go a))]
      [`(js ,path ,es) `(js ,path ,(map go es))]
      [`(eq ,a ,b) `(eq ,(go a) ,(go b))]
      [`(not ,a) `(not ,(go a))]))
  (go e))
;; target 用在 cell-set 的第一个参数上 (往哪个单元格放), 默认同 f
(define (map-op f op [target f])
  (match op
    [`(resource cell-set (,c . ,es)) `(resource cell-set (,(map-expr target c) . ,(for/list ([e es]) (map-expr f e))))]
    [(or `(read ,_) `(read? ,_) `(await ,_) '(entry) '(data) `(spawn ,_ ,_)) op]
    [`(ext ,e ,w) `(ext ,(map-expr f e) ,w)]
    [`(resource ,path ,es) `(resource ,path ,(for/list ([e es]) (map-expr f e)))]
    [`(put ,k ,e) `(put ,k ,(map-expr f e))]
    [`(provide ,k ,e) `(provide ,k ,(map-expr f e))]
    [`(emit ,ev ,e) `(emit ,ev ,(map-expr f e))]
    [`(update-data ,e) `(update-data ,(map-expr f e))]))
(define (map-term f t [target f])
  (define (go t)
    (match t
      [(or '(done) `(fail ,_)) t]
      [`(bind ,op ,x ,r) `(bind ,(map-op f op target) ,x ,(go r))]
      [`(step ,op ,r) `(step ,(map-op f op target) ,(go r))]
      [`(on ,ev ,x ,sc ,h ,r)
       `(on ,ev ,x ,(and sc (list (car sc) (and (cadr sc) (map-expr f (cadr sc))) (caddr sc))) ,(go h) ,(go r))]
      [`(if ,c ,a ,b) `(if ,(map-expr f c) ,(go a) ,(go b))]
      [`(seq ,a ,b) `(seq ,(go a) ,(go b))]
      [`(try ,a ,b) `(try ,(go a) ,(go b))]
      [`(loop ,e ,n ,x ,r) `(loop ,(map-expr f e) ,n ,x ,(go r))]
      [`(par ,bs) `(par ,(map go bs))]
      [`(at ,l ,r) `(at ,l ,(go r))]))
  (go t))

;; 项里绑定的变量号
(define (bound t)
  (match t
    [(or '(done) `(fail ,_)) '()]
    [`(bind ,_ ,x ,r) (cons x (bound r))]
    [`(step ,_ ,r) (bound r)]
    [`(on ,_ ,x ,_ ,h ,r) (cons x (append (bound h) (bound r)))]
    [`(if ,_ ,a ,b) (append (bound a) (bound b))]
    [(or `(seq ,a ,b) `(try ,a ,b)) (append (bound a) (bound b))]
    [`(loop ,_ ,_ ,x ,r) (cons x (bound r))]
    [`(par ,bs) (append-map bound bs)]
    [`(at ,_ ,r) (bound r)]))

;; 项里 (连同还没展开的块) 是调用期引用的变量号
(define (cell-vars t)
  (match t
    [(or '(done) `(fail ,_)) '()]
    [`(bind (resource cell ,_) ,x ,r) (cons x (cell-vars r))]
    [(or `(bind ,_ ,_ ,r) `(step ,_ ,r) `(loop ,_ ,_ ,_ ,r) `(at ,_ ,r)) (cell-vars r)]
    [(or `(on ,_ ,_ ,_ ,a ,b) `(if ,_ ,a ,b) `(seq ,a ,b) `(try ,a ,b) `(part ,_ ,a ,b)) (append (cell-vars a) (cell-vars b))]
    [`(par ,bs) (append-map cell-vars bs)]))

;; 自由变量: ((变量号 . 字段名) ...), 按第一次出现的次序. 字段名取使用处的名字; 两个不同的变量同名时 (模板的卫生造成) 加后缀
(define (captures t)
  (define inner (for/hasheqv ([x (bound t)]) (values x #t)))
  (define out '())
  (map-term (λ (v)
              (match-define `(var ,x ,hint) v)
              (unless (or (hash-ref inner x #f) (assv x out))
                (define base (symbol->string (or hint 'x)))
                (define used (map cdr out))
                (define name (let loop ([n 1])
                               (define s (if (= n 1) base (format "~a_~a" base n)))
                               (if (member s used) (loop (add1 n)) s)))
                (set! out (cons (cons x name) out)))
              v)
            t)
  (reverse out))

;;; ------------------------------------------------------------------
;;; 2. 展开. 交回 (values 新的项 它提供的环境键 ((键 . 位置) ...)); 生成的插件按源码次序交给 emit!
(define (at loc t) (if loc `(at ,loc ,t) t))
(define (elaborate outer fresh emit! t)
  ;; full: 环境键与块的全名都以外层插件的名字开头, 嵌套的块也是 (块名在一个插件里唯一)
  (define (full n) (string-append (plugin-name outer) "/" n))
  ;; 块不写在这些地方 (lang.rkt 在展开期拒绝), 所以里面没有要提供的键
  (define (none t) (let-values ([(t ks) (go t)]) (unless (null? ks) (error 'part "块写在了不能写的地方")) t))
  ;; 某个分支没有走到的块: 在那个分支的开头补一个空的环境, 每条走到末尾的路径才都恰好提供一次 (I1). 那条路径上没有人读它
  (define (fill t have want)
    (for/fold ([t t]) ([k (reverse want)] #:unless (assoc (car k) have))
      (at (cdr k) `(step (provide ,(car k) (record ())) ,t))))
  (define cells (cell-vars t))
  (define (go t)
    (match t
      [(or '(done) `(fail ,_)) (values t '())]
      [`(bind ,op ,x ,r) (let-values ([(r ks) (go r)]) (values `(bind ,op ,x ,r) ks))]
      [`(step ,op ,r) (let-values ([(r ks) (go r)]) (values `(step ,op ,r) ks))]
      [`(at ,l ,r) (let-values ([(r ks) (go r)]) (values `(at ,l ,r) ks))]
      [`(on ,ev ,x ,sc ,h ,r) (let-values ([(r ks) (go r)]) (values `(on ,ev ,x ,sc ,(none h) ,r) ks))]
      [`(if ,c ,a ,b)
       (define-values (a* ka) (go a))
       (define-values (b* kb) (go b))
       (values `(if ,c ,(fill a* ka kb) ,(fill b* kb ka)) (append ka kb))]
      [`(seq ,a ,b)
       (define-values (a* ka) (go a))
       (define-values (b* kb) (go b))
       (values `(seq ,a* ,b*) (append ka kb))]
      [`(try ,a ,b) (values `(try ,(none a) ,(none b)) '())]
      [`(loop ,e ,n ,x ,r) (values `(loop ,e ,n ,x ,(none r)) '())]
      [`(par ,bs) (values `(par ,(map none bs)) '())]
      [`(part ,bl ,body ,r)
       ;; 先展开里层的块: 它捕获的变量出现在它的 provide 里, 于是也算进这一块的捕获, 逐层传下去
       (define-values (body* inner) (go body))
       (define caps (captures body*))
       (define key (and (pair? caps) (string-append (full (block-name bl)) "%env")))
       (define loc (block-loc bl))
       (define term
         (cond
           [key
            (define env (fresh))
            (define (of-env v) (cond [(assv (cadr v) caps) => (λ (c) `(field (var ,env env) ,(cdr c)))] [else v]))
            ;; 捕获的调用期引用: 在块里另取一个归这一块的视图, 这一块 Active 了才打开 (PARTS.md 3.2).
            ;; 只拿它来放服务 (cell-set 的目标, 即 #:late 展开出的块) 的不用
            (define used '())
            (map-term (λ (v) (set! used (cons (cadr v) used)) v) body* values)
            (define views (for/list ([c caps] #:when (and (memv (car c) cells) (memv (car c) used))) (cons (car c) (fresh))))
            (define closed
              (map-term (λ (v) (cond [(assv (cadr v) views) => (λ (w) `(var ,(cdr w) ,(caddr v)))] [else (of-env v)]))
                        body* of-env))
            (at loc `(bind (read ,key) ,env
                           ,(for/fold ([r closed]) ([w (reverse views)])
                              (at loc `(bind (resource cell (,(of-env `(var ,(car w) #f)))) ,(cdr w) ,r)))))]
           [else body*]))
       (define q (plugin (full (block-name bl)) (plugin-host outer) (block-inject bl) (if key (list key) '())
                         (block-optional bl) (map car inner) '() (block-ports bl) (λ () (reflect term))))
       (plugin-at q loc)
       (emit! q)
       (define-values (r* kr) (go r))
       (define sp (at loc `(step (spawn ,q #f) ,r*)))
       (if key
           (values `(step (provide ,key (record ,(for/list ([c caps]) (cons (cdr c) `(var ,(car c) ,(string->symbol (cdr c))))))) ,sp)
                   (cons (cons key loc) kr))
           (values sp kr))]))
  (go t))

;;; ------------------------------------------------------------------
;;; 3. 解释回去
(define (reflect t)
  (define (ex env e)
    (define (go e)
      (match e
        [`(var ,x ,_) (hash-ref env x)]
        [`(lit ,v) (lit/r v)]
        [`(field ,a ,k) (field/r (go a) k)]
        [`(record ,kvs) (record/r (for/list ([kv kvs]) (cons (car kv) (go (cdr kv)))))]
        [`(list ,es) (list/r (map go es))]
        [`(present ,a) (present/r (go a))]
        [`(js ,path ,es) (js/r path (map go es))]
        [`(eq ,a ,b) (eq/r (go a) (go b))]
        [`(not ,a) (not/r (go a))]))
    (go e))
  (let go ([t t] [env (hasheqv)])
    (define (under x r) (λ (v) (go r (hash-set env x v))))
    (match t
      ['(done) (done/r)]
      [`(fail ,m) (fail/r m)]
      [`(bind ,op ,x ,r)
       (define κ (under x r))
       (match op
         [`(read ,k) (read/r k κ)]
         [`(read? ,k) (read?/r k κ)]
         [`(await ,k) (await/r k κ)]
         ['(entry) (entry/r κ)]
         ['(data) (data/r κ)]
         [`(ext ,e ,w) (ext/r (ex env e) κ w)]
         [`(resource ,path ,es) (resource/r path (for/list ([e es]) (ex env e)) κ)])]
      [`(step ,op ,r)
       (match op
         [`(put ,k ,e) (put/r k (ex env e) (go r env))]
         [`(provide ,k ,e) (provide/r k (ex env e) (go r env))]
         [`(spawn ,c ,m) (spawn/r c (go r env) m)]
         [`(emit ,ev ,e) (emit/r ev (ex env e) (go r env))]
         [`(update-data ,e) (update-data/r (ex env e) (go r env))])]
      [`(on ,ev ,x ,sc ,h ,r)
       (on/r ev (under x h) (go r env)
             (and sc (list (car sc) (and (cadr sc) (λ (v) (ex (hash-set env x v) (cadr sc)))) (caddr sc))))]
      [`(if ,c ,a ,b) (if/r (ex env c) (go a env) (go b env))]
      [`(seq ,a ,b) (seq/r (go a env) (go b env))]
      [`(try ,a ,b) (try/r (go a env) (go b env))]
      [`(loop ,e ,n ,x ,r) (loop/r (ex env e) n (under x r))]
      [`(par ,bs) (par/r (for/list ([b bs]) (go b env)))]
      [`(at ,l ,r) (at/r l (go r env))])))

;; 没有块的插件物化后直接解释回去的程序体: 应与原来的给出同样的输出 (parts/roundtrip.rkt 用它测 1 与 3)
(define (roundtrip-body p) (let ([t (cdr (reify p #t))]) (λ () (reflect t))))

;;; ------------------------------------------------------------------
;; 插件 -> 块生成的插件 (里层在前, 按源码次序) 与它自己. 外层的 provide 与程序体就地改掉, 旁表 (位置、数据) 与 spawn 它的引用照旧
(define (complete p)
  (match (reify p)
    [#f (list p)]
    [(cons n t)
     (define made '())
     (define-values (t* ks)
       (elaborate p (λ () (set! n (add1 n)) n) (λ (q) (set! made (cons q made))) t))
     (set-plugin-provide! p (append (plugin-provide p) (map car ks)))
     (set-plugin-body! p (λ () (reflect t*)))
     (append (reverse made) (list p))]))

;; 插件的位置, 写成 "文件:行: " (文件相对当前目录, 以 / 分隔, 同 gen.rkt 的报告); 没有位置时为空
(define (where p)
  (define loc (plugin-loc p))
  (if loc
      (format "~a:~a: " (string-join (map (λ (e) (if (path? e) (path->string e) ".."))
                                          (explode-path (find-relative-path (current-directory) (simplify-path (car loc)))))
                                     "/")
              (cadr loc))
      ""))

(define (complete-parts ps)
  (define out (append-map complete ps))
  (define dup (check-duplicates out #:key plugin-name))
  (when dup
    (raise-user-error (format "~a错误: 有两个插件都叫 ~a: 块的全名是 外层/块名, 不能与另一个插件重名" (where dup) (plugin-name dup))))
  out)
