#lang racket/base
;;; lang.rkt —— 插件 EDSL 的模块语言. 插件文件写作  #lang s-exp "lang.rkt".
;;;
;;; 这个语言只导出 define-plugin. 插件模块拿不到 Racket 的 if, set!, require, 函数应用,
;;; 所以宿主层面检查操作结果的代码写不出来: 语言限制代替了 Haskell/OCaml 中的参数性.
;;; 键是否声明在展开期检查, 错误指向源码位置.
;;;
;;; 宿主端口: (define-plugin p #:host dsh ...) 时, ../hosts/dsh.json 中列出的键是宿主端口 (与运行时
;;; runtime/dsh.js 用同一张表). 端口只能写在 #:inject 或 #:optional 中; 不能 provide; 只有标了 read 的
;;; 端口能 read (得到宿主服务本身); put 的值必须写成 record 字面量, 字段要符合端口的某一种形状.
;;; 没有 #:host 的插件, 同名的键仍是普通的 EDSL 键.
;;;
;;; 外部读取: (x <- ext e) 向外部世界问请求 e, 按回答继续; 一次运行里同一个请求同一个回答, 外部拒绝即加载失败.
;;;
;;; 资源: (x <- resource "path" e ...) 获取载荷模块给出的资源, 它的 release 是不是 acquire 的逆是载荷义务;
;;; (x <- resource interval ms f) 这样以名字写的是运行时的原语, 逆由运行时给出 (docs/PRIMITIVES.md).
;;;
;;; 层目标 (docs/LAYERS.md): 端口表里带 layer 的端口是宿主声明的层目标, 只能写进 #:inject. put 的值是一层:
;;; 值层 (record [set v] [prio n]), v 写成字面量时要在端口表的 values 里; 包装层 (record [wrap (js ...)] [prio n]),
;;; wrap 不能是字面量; 组合层每层取一种角色 (record [observe|args|result|around (js ...)] [prio n]) 或
;;; (record [claim (js ...)] [run (js ...)] [prio n]), 函数都不能是字面量 (docs/LAYERS.md 2.3).
;;; prio 写成字面量时要是非负整数. 实际值由所有者从全部层推导 (runtime/layers.js).
;;;
;;; 宿主的作用域 (交集生命期, docs/EDSL.md 10.9): (on ev (x) #:scope s e body ...) 的反应子 fiber 依赖作用域 s
;;; 的实例 e (e 可以用 x), 实例与插件任一方结束即撤销. 作用域 s 在端口表的 scopes 中声明, 它的端口只能在
;;; 这样的反应里 put (形状检查同上), 别处一律报错.
;;; (each s (x) body ...) 按作用域 s 现有的实例集合维持子 fiber (docs/EDSL.md 10.34): 每个实例 x 一个, 依赖它的条目,
;;; 端口同 #:scope 的反应; 与 on 不同, 不等事件, 插件装上时已有的实例也有. 按谓词挑实例写在 body 里.
;;; (v <- entry) 只能写在 each 与 on #:scope 的体里: v 是这个子 fiber 所在实例的条目的冻结值 (docs/EDSL.md 10.49).
;;; 条目变了, 子 fiber 按新值重新加载 (条目键重新提供), 所以谓词读它就是"按谓词维持".
;;;
;;; 键卫生 (keys/, docs/EDSL.md 10.18): #:provide 里的名字是私有的, 只给本插件 spawn 出的子孙用; 要给别的插件
;;; 用写进 #:export, 可以带优先级 [名字 n] (默认 0), 导出名有多个提供者时按优先级选, 并列即谁都不生效 (不是失败).
;;; 依赖分两种: #:inject 与 #:optional 是导出名; #:local 是祖先私有地提供的名字. 一个名字只能是一种依赖,
;;; 也只能是私有或导出之一; 端口不能写进 #:local、#:export.
;;;
;;; 平台 (docs/EDSL.md 10.28): 生成器按一个目标平台跑解释 (sym.rkt 的 current-platform, 默认 linux).
;;; (platform-case [(win32) s ...] ... [else s ...]) 按目标平台选一组语句, 没有匹配的子句且没有 else 时生成失败;
;;; (define-plugin p #:platform (win32) ...) 的插件只在列出的平台上生成, spawn 了别的平台上的插件是链接期错误.
;;; 选择在生成时做, 输出里没有分支: 每个平台各得一张静态的图. 平台名只能是 linux、win32、darwin.

(require (for-syntax racket/base racket/list racket/string syntax/parse json racket/runtime-path)
         racket/stxparam "sym.rkt")

;; (list inject optional provide ports scopes local), inject optional provide local 是符号列表 (provide 是私有
;; 与导出的全部名字), ports 与 scopes 是端口表的两部分 (无宿主时为空表); 在 define-plugin 外为 #f
(define-syntax-parameter declared #f)

;; 插件 -> 它的 #:platform 列表 (没写的插件不在表里, 所有平台都生成)
(define platform-table (make-weak-hasheq))
(define (on-platform? p)
  (define ps (hash-ref platform-table p #f))
  (or (not ps) (and (member (current-platform) ps) #t)))
(define (with-platforms p ps) (hash-set! platform-table p ps) p)
(define (no-platform-graph)
  (error 'platform-case (format "程序没有为平台 ~a 写图" (current-platform))))
(define-syntax-parameter reacting? #f)
;; 带作用域的反应里: 该作用域的端口表 (符号 -> jsexpr); 别处为 #f
(define-syntax-parameter in-scope #f)

(begin-for-syntax
  (define-runtime-path hosts-dir "../hosts")
  ;; 宿主名 -> 端口表 (符号 -> jsexpr)
  (define (load-host who h)
    (define f (build-path hosts-dir (format "~a.json" (syntax-e h))))
    (unless (file-exists? f) (raise-syntax-error who (format "没有宿主 ~a 的端口表" (syntax-e h)) h))
    (call-with-input-file f read-json))
  (define (port-spec k)
    (define d (syntax-parameter-value #'declared))
    (hash-ref (cadddr d) (syntax-e k) #f))
  ;; 当前反应的作用域端口
  (define (scope-port-spec k)
    (define sc (syntax-parameter-value #'in-scope))
    (and sc (hash-ref sc (syntax-e k) #f)))
  ;; k 是不是宿主某个作用域的端口 (用在作用域外时报错)
  (define (scope-port-elsewhere k)
    (define d (syntax-parameter-value #'declared))
    (for/first ([(name sc) (in-hash (list-ref d 4))]
                #:when (hash-ref (hash-ref sc 'ports) (syntax-e k) #f))
      name))
  ;; 原语 (runtime/rt.js 的 prims, docs/PRIMITIVES.md): 名字 -> 参数个数. 两个计时器的第一个参数是毫秒数,
  ;; 写成字面量时在展开期检查 (interval 要大于 0, timeout 不小于 0); 不是字面量的, 由 acquire 在运行时检查.
  ;; process 要命令与参数列表, 选项可省: 命令写成字面量时必须是非空字符串, 参数写成 (list ...) 时其中的字面量
  ;; 必须是字符串, 选项写成 (record ...) 时字段只能是 cwd 与 env. 别的写法由 acquire 在运行时检查.
  ;; calls 不要参数: 调用期作用域, 句柄交给载荷 (runtime/rt.js 的 openScope)
  ;; listen 要端口与处理器, 选项可省: 端口写成字面量时要在 0..65535 (0 由系统选), 选项写成 (record ...) 时
  ;; 字段只能是 host. connect 要 URL, 选项可省: URL 写成字面量时要以 ws:// 或 wss:// 开头, 选项写成 (record ...)
  ;; 时字段只能是 timeout (获取超时的毫秒数, 写成字面量时要是正整数).
  ;; watch 要路径与处理器, 选项可省: 路径写成字面量时要是非空字符串, 选项写成 (record ...) 时字段只能是
  ;; recursive, 写成字面量时要是布尔.
  ;; worker 要脚本路径 (相对 edsl/), 选项可省: 路径写成字面量时要是非空字符串, 选项写成 (record ...) 时字段
  ;; 只能是 data (交给线程的 workerData).
  (define prims '((interval 2) (timeout 2) (process 2 3) (calls 0) (listen 2 3) (connect 1 2) (watch 2 3) (worker 1 2)))
  (define (check-prim! p args)
    (define n (assq (syntax-e p) prims))
    (unless n
      (raise-syntax-error 'resource
        (format "没有原语 ~a (有: ~a); 载荷模块写成路径字符串" (syntax-e p)
                (string-join (map (λ (x) (symbol->string (car x))) prims) ", "))
        p))
    (define as (syntax->list args))
    (unless (memv (length as) (cdr n))
      (raise-syntax-error 'resource
        (format "原语 ~a 要 ~a 个参数, 给了 ~a 个" (syntax-e p)
                (string-join (map number->string (cdr n)) " 或 ") (length as))
        p))
    (case (syntax-e p)
      [(interval timeout)
       (define ms (syntax-e (car as)))
       (when (and (exact-integer? ms) (or (< ms 0) (and (eq? (syntax-e p) 'interval) (= ms 0))))
         (raise-syntax-error 'resource (format "原语 ~a 的毫秒数不能是 ~a" (syntax-e p) ms) (car as)))]
      [(process)
       (define cmd (syntax-e (car as)))
       (when (and (not (pair? cmd)) (not (symbol? cmd)) (not (and (string? cmd) (> (string-length cmd) 0))))
         (raise-syntax-error 'resource "process 的命令要是非空字符串" (car as)))
       (syntax-parse (cadr as)
         #:datum-literals (list)
         [(list e ...)
          (for ([e (syntax->list #'(e ...))])
            (define v (syntax-e e))
            (when (and (not (pair? v)) (not (symbol? v)) (not (string? v)))
              (raise-syntax-error 'resource "process 的参数要是字符串" e)))]
         [_ (void)])
       (when (= (length as) 3)
         (syntax-parse (caddr as)
           #:datum-literals (record)
           [(record [f:id _] ...)
            (for ([f (syntax->list #'(f ...))])
              (unless (memq (syntax-e f) '(cwd env))
                (raise-syntax-error 'resource (format "process 没有选项 ~a (有: cwd, env)" (syntax-e f)) f)))]
           [_ (void)]))]
      [(listen)
       (define port (syntax-e (car as)))
       (when (and (not (pair? port)) (not (symbol? port)) (not (and (exact-integer? port) (<= 0 port 65535))))
         (raise-syntax-error 'resource (format "listen 的端口要是 0 到 65535 的整数, 给了 ~a" port) (car as)))
       (when (= (length as) 3)
         (syntax-parse (caddr as)
           #:datum-literals (record)
           [(record [f:id _] ...)
            (for ([f (syntax->list #'(f ...))])
              (unless (eq? (syntax-e f) 'host)
                (raise-syntax-error 'resource (format "listen 没有选项 ~a (有: host)" (syntax-e f)) f)))]
           [_ (void)]))]
      [(connect)
       (define url (syntax-e (car as)))
       (when (and (not (pair? url)) (not (symbol? url)) (not (and (string? url) (regexp-match? #rx"^wss?://" url))))
         (raise-syntax-error 'resource "connect 的 URL 要以 ws:// 或 wss:// 开头" (car as)))
       (when (= (length as) 2)
         (syntax-parse (cadr as)
           #:datum-literals (record)
           [(record [f:id v] ...)
            (for ([f (syntax->list #'(f ...))] [v (syntax->list #'(v ...))])
              (unless (eq? (syntax-e f) 'timeout)
                (raise-syntax-error 'resource (format "connect 没有选项 ~a (有: timeout)" (syntax-e f)) f))
              (define ms (syntax-e v))
              (when (and (not (pair? ms)) (not (symbol? ms)) (not (and (exact-integer? ms) (> ms 0))))
                (raise-syntax-error 'resource (format "connect 的超时要是正整数毫秒, 给了 ~a" ms) v)))]
           [_ (void)]))]
      [(watch)
       (define p (syntax-e (car as)))
       (when (and (not (pair? p)) (not (symbol? p)) (not (and (string? p) (> (string-length p) 0))))
         (raise-syntax-error 'resource "watch 的路径要是非空字符串" (car as)))
       (when (= (length as) 3)
         (syntax-parse (caddr as)
           #:datum-literals (record)
           [(record [f:id v] ...)
            (for ([f (syntax->list #'(f ...))] [v (syntax->list #'(v ...))])
              (unless (eq? (syntax-e f) 'recursive)
                (raise-syntax-error 'resource (format "watch 没有选项 ~a (有: recursive)" (syntax-e f)) f))
              (define b (syntax-e v))
              (when (and (not (pair? b)) (not (symbol? b)) (not (boolean? b)))
                (raise-syntax-error 'resource (format "watch 的 recursive 要是布尔, 给了 ~a" b) v)))]
           [_ (void)]))]
      [(worker)
       (define p (syntax-e (car as)))
       (when (and (not (pair? p)) (not (symbol? p)) (not (and (string? p) (> (string-length p) 0))))
         (raise-syntax-error 'resource "worker 的脚本要是非空字符串 (相对 edsl/ 的路径)" (car as)))
       (when (= (length as) 2)
         (syntax-parse (cadr as)
           #:datum-literals (record)
           [(record [f:id _] ...)
            (for ([f (syntax->list #'(f ...))])
              (unless (eq? (syntax-e f) 'data)
                (raise-syntax-error 'resource (format "worker 没有选项 ~a (有: data)" (syntax-e f)) f)))]
           [_ (void)]))]))
  (define (port-read! who k)
    (define spec (port-spec k))
    (when (and spec (not (hash-ref spec 'read #f)))
      (raise-syntax-error who (format "端口 ~a 不能 read" (syntax-e k)) k)))
  ;; 对象目标 (docs/LAYERS.md 2.5): methods 写成 record 字面量, 每个字段是对象的一个成员, 值是那个成员的一层,
  ;; 不能带 prio (成员的优先级是整个对象的); 成员的一层再按成员自己的端口检查.
  (define (object-check! k layer e)
    (syntax-parse e
      #:datum-literals (record)
      [(record [f:id v] ...)
       (for ([f (syntax->list #'(f ...))] [v (syntax->list #'(v ...))] #:when (eq? (syntax-e f) 'methods))
         (syntax-parse v
           #:datum-literals (record)
           [(record [m:id mv] ...)
            (for ([m (syntax->list #'(m ...))] [mv (syntax->list #'(mv ...))])
              (unless (member (symbol->string (syntax-e m)) (hash-ref layer 'methods))
                (raise-syntax-error 'put (format "对象目标 ~a 没有成员 ~a (有: ~a)" (syntax-e k) (syntax-e m)
                                                 (string-join (hash-ref layer 'methods) " "))
                                    m))
              (syntax-parse mv
                #:datum-literals (record)
                [(record [g:id _] ...)
                 (when (memq 'prio (syntax->datum #'(g ...)))
                   (raise-syntax-error 'put (format "对象目标 ~a 的成员 ~a 不能带 prio: 优先级是整个对象的" (syntax-e k) (syntax-e m)) mv))]
                [_ (raise-syntax-error 'put (format "对象目标 ~a 的成员 ~a 要写成 record 字面量" (syntax-e k) (syntax-e m)) mv)])
              (port-put! m mv))]
           [_ (raise-syntax-error 'put (format "对象目标 ~a 的 methods 要写成 record 字面量" (syntax-e k)) v)]))]))
  (define (port-put! k e [spec (port-spec k)])
    (when spec
      (define shapes (hash-ref spec 'put #f))
      (unless shapes (raise-syntax-error 'put (format "端口 ~a 不能 put" (syntax-e k)) k))
      (syntax-parse e
        #:datum-literals (record)
        [(record [f:id _] ...)
         (define fs (map symbol->string (syntax->datum #'(f ...))))
         (unless (for/or ([sh shapes])
                   (define req (hash-ref sh 'required)) (define opt (hash-ref sh 'optional))
                   (and (for/and ([r req]) (member r fs))
                        (for/and ([f fs]) (or (member f req) (member f opt)))))
           (raise-syntax-error
            'put
            (format "端口 ~a 的 put 字段 (~a) 不符合任何一种形状: ~a" (syntax-e k) (string-join fs " ")
                    (string-join (for/list ([sh shapes])
                                   (format "(~a~a)" (string-join (hash-ref sh 'required) " ")
                                           (string-append* (for/list ([o (hash-ref sh 'optional)]) (format " [~a]" o)))))
                                 " 或 "))
            e))
         (define layer (hash-ref spec 'layer #f))
         (when layer (layer-check! k layer e))
         (when (and layer (equal? (hash-ref layer 'kind #f) "object")) (object-check! k layer e))]
        [_ (raise-syntax-error 'put (format "端口 ~a 的 put 值要写成 record 字面量" (syntax-e k)) e)]))))

;; 层目标的 put: 值层的 set 写成字面量时要在值域里, 包装层的 wrap 与组合层各角色的函数不能是字面量, prio 写成字面量时要是非负整数
(define-for-syntax (layer-check! k layer e)
  (syntax-parse e
    #:datum-literals (record)
    [(record [f:id v] ...)
     (for ([f (syntax->list #'(f ...))] [v (syntax->list #'(v ...))])
       (define d (syntax-e v))
       (define lit? (not (or (pair? d) (symbol? d))))
       (case (syntax-e f)
         [(set)
          (define vals (hash-ref layer 'values #f))
          (when (and lit? vals (not (member d vals)))
            (raise-syntax-error 'put (format "层目标 ~a 的值 ~s 不在值域里 (有: ~a)" (syntax-e k) d
                                             (string-join (map (λ (x) (format "~s" x)) vals) " "))
                                v))]
         [(wrap observe args claim run result around)
          (when lit? (raise-syntax-error 'put (format "层目标 ~a 的 ~a 要是载荷闭包 (js ...)" (syntax-e k) (syntax-e f)) v))]
         [(prio) (when (and lit? (not (exact-nonnegative-integer? d)))
                   (raise-syntax-error 'put "层的 prio 要是非负整数" v))]
         [(sig) (sig-check! k layer v)]
         [(outside)
          ;; 相对声明 (docs/LAYERS.md 2.6): 标记的列表; 写成字面量时每一项都要是字符串
          (syntax-parse v
            #:datum-literals (list)
            [(list t ...)
             (for ([t (syntax->list #'(t ...))])
               (define d (syntax-e t))
               (unless (or (string? d) (pair? d) (symbol? d))
                 (raise-syntax-error 'put (format "层目标 ~a 的 ~a 要是标记 (字符串) 的列表" (syntax-e k) (syntax-e f)) t)))]
            [_ (when lit? (raise-syntax-error 'put (format "层目标 ~a 的 ~a 要写成 (list ...)" (syntax-e k) (syntax-e f)) v))])]
         [else (void)]))]))

;; 层的 sig (接口要求, research/layers-advice.md 课题 A): 写成 record 字面量时, 目标要声明了 sig, 且字面量字段与之相同.
;; 不是字面量的由运行时查 (runtime/layers.js 的 checkSig).
(define-for-syntax (sig-check! k layer v)
  (define tsig (hash-ref layer 'sig #f))
  (syntax-parse v
    #:datum-literals (record)
    [(record [g:id w] ...)
     (unless tsig (raise-syntax-error 'put (format "层目标 ~a 没有声明 sig, 层的 sig 无从核对" (syntax-e k)) v))
     (for ([g (syntax->list #'(g ...))] [w (syntax->list #'(w ...))])
       (define d (syntax-e w))
       (when (and (not (or (pair? d) (symbol? d))) (not (equal? d (hash-ref tsig (syntax-e g) (void)))))
         (raise-syntax-error 'put (format "层目标 ~a 的 sig.~a 是 ~s, 层要求 ~s" (syntax-e k) (syntax-e g)
                                          (hash-ref tsig (syntax-e g) "(没有)") d)
                             w)))]
    [_ (when (not (or (pair? (syntax-e v)) (symbol? (syntax-e v))))
         (raise-syntax-error 'put "层的 sig 要写成 record" v))]))

(provide (rename-out [module-begin #%module-begin]) define-plugin)

;; 贡献键 (docs/EDSL.md 10.19): 对 EDSL 键的 put 写成 record 字面量时, 检查贡献的字段. tag 由运行时填, 不能写;
;; name 是字符串, public 是布尔, prio 是非负整数 (写成字面量时在这里查, 不是字面量的由运行时查).
(define-for-syntax (contrib-check! e)
  (syntax-parse e
    #:datum-literals (record)
    [(record [f:id v] ...)
     (for ([f (syntax->list #'(f ...))] [v (syntax->list #'(v ...))])
       (define d (syntax-e v))
       (define lit? (not (or (pair? d) (symbol? d))))
       (case (syntax-e f)
         [(tag) (raise-syntax-error 'put "贡献不能带 tag: 标记由运行时按贡献者填" f)]
         [(name) (when (and lit? (not (string? d))) (raise-syntax-error 'put "贡献的 name 要是字符串" v))]
         [(public) (when (and lit? (not (boolean? d))) (raise-syntax-error 'put "贡献的 public 要是布尔" v))]
         [(prio) (when (and lit? (not (exact-nonnegative-integer? d))) (raise-syntax-error 'put "贡献的 prio 要是非负整数" v))]
         [else (void)]))]
    [_ (void)]))

(begin-for-syntax
  (define (check-platform! f)
    (unless (memq (syntax-e f) '(linux win32 darwin))
      (raise-syntax-error 'platform (format "没有平台 ~a (有: linux, win32, darwin)" (syntax-e f)) f))))

;; platform-case 的子句: 在解释运行时按目标平台选, 只有选中的那组语句进入 repr
(define-syntax (platform-sel stx)
  (syntax-parse stx
    #:datum-literals (else)
    [(_) #'(no-platform-graph)]
    [(_ [else s ...]) #'(stmts s ...)]
    [(_ [(f:id ...) s ...] c ...)
     (for ([f (syntax->list #'(f ...))]) (check-platform! f))
     #'(if (member (current-platform) (list (symbol->string 'f) ...)) (stmts s ...) (platform-sel c ...))]))

(define-for-syntax (check-key! who k kinds)
  (define d (syntax-parameter-value #'declared))
  (define names (append* (for/list ([kind kinds])
                           (case kind [(inject) (car d)] [(optional) (cadr d)] [(provide) (caddr d)]
                             [(local) (list-ref d 5)]))))
  (unless (memq (syntax-e k) names)
    (raise-syntax-error who (format "键 ~a 没有在 ~a 中声明" (syntax-e k)
                                    (string-join (for/list ([x kinds]) (format "#:~a" x)) " 或 "))
                        k)))

(define-syntax (module-begin stx)
  (syntax-parse stx
    #:datum-literals (define-plugin)
    [(_ (~and form (define-plugin name:id . _)) ...)
     #'(#%module-begin form ... (define plugins (filter on-platform? (list name ...))) (provide plugins name ...))]))

(define-syntax (define-plugin stx)
  (syntax-parse stx
    [(_ name:id
        (~alt (~optional (~seq #:host h:id))
              (~optional (~seq #:platform (pf:id ...)))
              (~optional (~seq #:inject (i:id ...)))
              (~optional (~seq #:local (l:id ...)))
              (~optional (~seq #:optional (o:id ...)))
              (~optional (~seq #:provide (p:id ...)))
              (~optional (~seq #:export ((~or* x:id [x:id xp:nat]) ...))))
        ...
        body ...)
     (define table (if (attribute h) (load-host 'define-plugin #'h) (hasheq)))
     (define ports (hash-ref table 'ports (hasheq)))
     (define scopes (hash-ref table 'scopes (hasheq)))
     (define ids-i (or (attribute i) '())) (define ids-l (or (attribute l) '()))
     (define ids-o (or (attribute o) '())) (define ids-p (or (attribute p) '())) (define ids-x (or (attribute x) '()))
     (define (ids which) (case which [(i) ids-i] [(l) ids-l] [(o) ids-o] [(p) ids-p] [(x) ids-x]))
     (for ([k (append (ids 'p) (ids 'x))] #:when (hash-ref ports (syntax-e k) #f))
       (raise-syntax-error 'define-plugin (format "端口 ~a 由宿主提供, 不能写进 #:provide 或 #:export" (syntax-e k)) k))
     (for ([k (ids 'o)] #:when (hash-ref (hash-ref ports (syntax-e k) (hasheq)) 'layer #f))
       (raise-syntax-error 'define-plugin (format "层目标 ~a 由所有者持有, 总在场, 只能写进 #:inject" (syntax-e k)) k))
     (for ([k (ids 'l)] #:when (hash-ref ports (syntax-e k) #f))
       (raise-syntax-error 'define-plugin (format "端口 ~a 由宿主提供, 不能写进 #:local" (syntax-e k)) k))
     ;; 一个名字只能是一种依赖, 也只能是私有或导出之一; 各列表里不能重复
     (define (dup-check! who groups)
       (define seen (make-hasheq))
       (for* ([g groups] [k g])
         (when (hash-ref seen (syntax-e k) #f)
           (raise-syntax-error 'define-plugin (format "~a ~a 写了两次" who (syntax-e k)) k))
         (hash-set! seen (syntax-e k) #t)))
     (dup-check! "依赖" (list (ids 'i) (ids 'l) (ids 'o)))
     (dup-check! "提供的名字" (list (ids 'p) (ids 'x)))
     (define prios (for/list ([xp (or (attribute xp) '())]) (and xp (syntax-e xp))))
     (for ([f (or (attribute pf) '())]) (check-platform! f))
     (with-syntax ([(i ...) (ids 'i)]
                   [(l ...) (ids 'l)]
                   [(o ...) (ids 'o)]
                   [(p ...) (ids 'p)]
                   [(x ...) (ids 'x)]
                   [(xn ...) (map (λ (n) (or n 0)) prios)]
                   [host (and (attribute h) (symbol->string (syntax-e #'h)))]
                   [(port ...) (for/list ([k (append (ids 'i) (ids 'o))] #:when (hash-ref ports (syntax-e k) #f)) k)]
                   [ports ports]
                   [scopes scopes]
                   [(pfs ...) (map (λ (f) (symbol->string (syntax-e f))) (or (attribute pf) '()))]
                   [wrap (if (attribute pf) #'with-platforms #'begin0)])
       #`(define name
          (plugin-at
          (wrap
           (plugin (symbol->string 'name)
                   host
                   (list (symbol->string 'i) ...)
                   (list (symbol->string 'l) ...)
                   (list (symbol->string 'o) ...)
                   (list (symbol->string 'p) ... (symbol->string 'x) ...)
                   (list (cons (symbol->string 'x) xn) ...)
                   (list (symbol->string 'port) ...)
                   (λ ()
                     (syntax-parameterize ([declared (list '(i ...) '(o ...) '(p ... x ...) 'ports 'scopes '(l ...))])
                       (stmts body ...))))
           '(pfs ...))
          '#,(or (loc-of stx) #f))))]))

;; 源码位置 (source map, docs/EDSL.md 7): 每条语句包一层 (at/r 位置 repr), 位置是 (源文件 行 列)
(begin-for-syntax
  ;; 宏模板里重建的语句 (如 (stmts (when c s ...) rest ...)) 带的是本文件的位置, 不算: 外层那条用户写的语句已经记下
  (define self (syntax-source #'here))
  (define (loc-of s)
    (define src (syntax-source s))
    (and (syntax-line s) (path? src) (not (equal? src self))
         (list (path->string src) (syntax-line s) (syntax-column s)))))

;; 语句序列 -> 程序: 第一条语句记下位置, 其余照 stmts1
(define-syntax (stmts stx)
  (syntax-parse stx
    [(_) #'(stmts1)]
    [(_ s rest ...)
     (define loc (loc-of #'s))
     (if loc
         (with-syntax ([loc loc]) #'(at/r 'loc (stmts1 s rest ...)))
         #'(stmts1 s rest ...))]))

(define-syntax (stmts1 stx)
  (syntax-parse stx
    #:datum-literals (<- read read? ext entry put provide spawn on resource when if fail platform-case)
    [(_) #'(done/r)]
    [(_ (platform-case c ...)) #'(platform-sel c ...)]
    [(_ (platform-case c ...) rest ...+) #'(seq/r (platform-sel c ...) (stmts rest ...))]
    [(_ (x:id <- read k:id) rest ...)
     (check-key! 'read #'k '(inject local provide))
     (port-read! 'read #'k)
     #'(read/r (symbol->string 'k) (λ (x) (stmts rest ...)))]
    ;; 外部读取 (errors/Async.v 的 EExt, docs/EDSL.md 10.20): 向外部世界问请求 e, x 绑定回答 (只能交给组合子)
    [(_ (x:id <- ext e) rest ...)
     #'(ext/r (expr e) (λ (x) (stmts rest ...)))]
    ;; 实例条目 (docs/EDSL.md 10.49): 只在带作用域的子 fiber 里, 那里条目键是依赖, 总在场
    [(_ (x:id <- (~and e entry)) rest ...)
     (unless (syntax-parameter-value #'in-scope)
       (raise-syntax-error 'entry "entry 只能写在 each 或 on #:scope 的体里 (别处没有所在的实例)" #'e))
     #'(entry/r (λ (x) (stmts rest ...)))]
    [(_ (x:id <- read? k:id) rest ...)
     (check-key! 'read? #'k '(optional))
     (port-read! 'read? #'k)
     #'(read?/r (symbol->string 'k) (λ (x) (stmts rest ...)))]
    [(_ (put k:id e) rest ...)
     #:when (scope-port-spec #'k)
     (port-put! #'k #'e (scope-port-spec #'k))
     #'(put/r (symbol->string 'k) (expr e) (stmts rest ...))]
    [(_ (put k:id e) rest ...)
     (define sc (scope-port-elsewhere #'k))
     (when sc
       (raise-syntax-error 'put (format "端口 ~a 只能在 #:scope ~a 的反应里 put" (syntax-e #'k) sc) #'k))
     ;; 可选键也可以 put: 分析器要求它在 (if (present? x) ...) 的 then 分支里, x 由 read? 读的正是这个键
     (check-key! 'put #'k '(inject local provide optional))
     (port-put! #'k #'e)
     (unless (port-spec #'k) (contrib-check! #'e))
     #'(put/r (symbol->string 'k) (expr e) (stmts rest ...))]
    [(_ (provide k:id e) rest ...)
     (when (syntax-parameter-value #'reacting?)
       (raise-syntax-error 'provide "反应中不能提供键" #'k))
     (when (port-spec #'k)
       (raise-syntax-error 'provide (format "端口 ~a 由宿主提供, 不能 provide" (syntax-e #'k)) #'k))
     (check-key! 'provide #'k '(provide))
     #'(provide/r (symbol->string 'k) (expr e) (stmts rest ...))]
    [(_ (spawn c:id) rest ...)
     #'(spawn/r c (stmts rest ...))]
    [(_ (on ev:str (x:id) #:scope s:id e body ...) rest ...)
     (define d (syntax-parameter-value #'declared))
     (define sc (hash-ref (list-ref d 4) (syntax-e #'s) #f))
     (unless sc (raise-syntax-error 'on (format "宿主没有作用域 ~a (要 #:host 且端口表的 scopes 中有它)" (syntax-e #'s)) #'s))
     (with-syntax ([sports (hash-ref sc 'ports)]
                   [(pn ...) (sort (map symbol->string (hash-keys (hash-ref sc 'ports))) string<?)])
       #'(on/r 'ev (λ (x) (syntax-parameterize ([reacting? #t] [in-scope 'sports]) (stmts body ...)))
               (stmts rest ...)
               (list (symbol->string 's) (λ (x) (expr e)) (list pn ...))))]
    [(_ (each s:id (x:id) body ...) rest ...)
     (define d (syntax-parameter-value #'declared))
     (define sc (hash-ref (list-ref d 4) (syntax-e #'s) #f))
     (unless sc (raise-syntax-error 'each (format "宿主没有作用域 ~a (要 #:host 且端口表的 scopes 中有它)" (syntax-e #'s)) #'s))
     (with-syntax ([sports (hash-ref sc 'ports)]
                   [(pn ...) (sort (map symbol->string (hash-keys (hash-ref sc 'ports))) string<?)])
       ;; 借 on/r 的口子: 事件为 #f 即 each, 作用域没有 of
       #'(on/r #f (λ (x) (syntax-parameterize ([reacting? #t] [in-scope 'sports]) (stmts body ...)))
               (stmts rest ...)
               (list (symbol->string 's) #f (list pn ...))))]
    [(_ (on ev:str (x:id) body ...) rest ...)
     #'(on/r 'ev (λ (x) (syntax-parameterize ([reacting? #t] [in-scope #f]) (stmts body ...)))
             (stmts rest ...)
             #f)]
    [(_ (x:id <- resource p:id e ...) rest ...)
     (check-prim! #'p #'(e ...))
     #'(resource/r 'p (list (expr e) ...) (λ (x) (stmts rest ...)))]
    [(_ (resource p:id e ...) rest ...)
     (check-prim! #'p #'(e ...))
     #'(resource/r 'p (list (expr e) ...) (λ (_) (stmts rest ...)))]
    [(_ (x:id <- resource path:str e ...) rest ...)
     #'(resource/r 'path (list (expr e) ...) (λ (x) (stmts rest ...)))]
    [(_ (resource path:str e ...) rest ...)
     #'(resource/r 'path (list (expr e) ...) (λ (_) (stmts rest ...)))]
    [(_ (fail m:str)) #'(fail/r 'm)]
    [(_ (when c s ...)) #'(if/r (expr c) (stmts s ...) (done/r))]
    [(_ (when c s ...) rest ...+) #'(seq/r (stmts (when c s ...)) (stmts rest ...))]
    [(_ (if c (s ...) (t ...))) #'(if/r (expr c) (stmts s ...) (stmts t ...))]
    [(_ (if c (s ...) (t ...)) rest ...+) #'(seq/r (stmts (if c (s ...) (t ...))) (stmts rest ...))]))

;; 表达式 -> repr. 变量只能是 <- 或 on 绑定的 repr.
(define-syntax (expr stx)
  (syntax-parse stx
    #:datum-literals (field record present? js eq? not list)
    [(_ v:str) #'(lit/r 'v)]
    [(_ v:exact-integer) #'(lit/r 'v)]
    [(_ v:boolean) #'(lit/r 'v)]
    [(_ x:id) #'x]
    [(_ (field e f:id)) #'(field/r (expr e) (symbol->string 'f))]
    [(_ (record [k:id e] ...)) #'(record/r (list (cons (symbol->string 'k) (expr e)) ...))]
    [(_ (list e ...)) #'(list/r (list (expr e) ...))]
    [(_ (present? e)) #'(present/r (expr e))]
    [(_ (js path:str e ...)) #'(js/r 'path (list (expr e) ...))]
    [(_ (eq? a b)) #'(eq/r (expr a) (expr b))]
    [(_ (not a)) #'(not/r (expr a))]))
