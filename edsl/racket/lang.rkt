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
;;; 读只有一个形式 (edsl/PRINCIPLES.md P2): (x <- read k) 读键 (#:optional 的键读到它的冻结部分或"缺席"),
;;; (x <- read k #:wait) 等可选键出现, (x <- read entry)、(x <- read data) 读所在实例的条目、根的持久数据.
;;; 外部读取: (x <- read (world e)) 向外部世界问请求 e, 按回答继续; 一次运行里同一个请求同一个回答, 外部拒绝即加载失败.
;;; 持续的外部读取: (x <- read (world e) #:live) 另外回答变了 (世界通知) 即重新问, 变了就重载这个组件 (edsl/PROTOTYPE.md 10.58).
;;;
;;; 条目配置: #:config ([f 类型] [f 类型 默认值] ...) 声明字段, 类型同 #:data, 没写默认值的必填; (x <- read config) 读校验过的
;;; 配置. 它是外部读取的一种来源: 请求是 { kind: "pluginConfig", fields }, 校验在运行时, 不合即外部拒绝.
;;;
;;; 资源: (x <- resource "path" e ...) 获取载荷模块给出的资源, 它的 release 是不是 acquire 的逆是载荷义务;
;;; (x <- resource interval ms f) 这样以名字写的是运行时的原语, 逆由运行时给出 (edsl/PRIMITIVES.md).
;;;
;;; 层目标 (docs/extensions/LAYERS.md): 端口表里带 layer 的端口是宿主声明的层目标, 只能写进 #:inject. put 的值是一层:
;;; 值层 (record [set v] [prio n]), v 写成字面量时要在端口表的 values 里; 包装层 (record [wrap (js ...)] [prio n]),
;;; wrap 不能是字面量; 组合层每层取一种角色 (record [observe|args|result|around (js ...)] [prio n]) 或
;;; (record [claim (js ...)] [run (js ...)] [prio n]), 函数都不能是字面量 (docs/extensions/LAYERS.md 2.3).
;;; prio 写成字面量时要是非负整数. 实际值由所有者从全部层推导 (runtime/layers.js).
;;;
;;; 宿主的作用域 (交集生命期, edsl/PROTOTYPE.md 10.9): (on ev (x) #:scope s e body ...) 的反应子 fiber 依赖作用域 s
;;; 的实例 e (e 可以用 x), 实例与插件任一方结束即撤销. 作用域 s 在端口表的 scopes 中声明, 它的端口只能在
;;; 这样的反应里 put (形状检查同上), 别处一律报错.
;;; (each s (x) body ...) 按作用域 s 现有的实例集合维持子 fiber (edsl/PROTOTYPE.md 10.34): 每个实例 x 一个, 依赖它的条目,
;;; 端口同 #:scope 的反应; 与 on 不同, 不等事件, 插件装上时已有的实例也有. 按谓词挑实例写在 body 里.
;;; (v <- read entry) 只能写在 each 与 on #:scope 的体里: v 是这个子 fiber 所在实例的条目的冻结值 (edsl/PROTOTYPE.md 10.49).
;;; (mount p) 同 (spawn p), 只是把子插件挂在所在作用域实例的上下文里 (dsh 的 agent.ctx.plugin, edsl/PROTOTYPE.md 10.59): 只能写在
;;; 端口表里标了 mount 的作用域的 each 与 on #:scope 的体里.
;;; 条目变了, 子 fiber 按新值重新加载 (条目键重新提供), 所以谓词读它就是"按谓词维持".
;;; (emit ev e) 发出事件 ev, 载荷 e (edsl/EDSL.md 第 18 节): 每个 Active、挂了 (on ev ...) 的 fiber 每挂一次起一个反应
;;; 子 fiber. 启动程序与反应里都能写. 处理器经 emit 与 spawn 连成的事件图不能有环 (契约证书的 B 查它).
;;; 持久数据 (edsl/PERSIST.md): #:data ([f 类型 默认值] ...) 声明根的数据, 类型是 int、string、bool、(list string)、
;;; (list int), 默认值是字面量 (列表写成 (list v ...)); 子插件写 #:data inherit 读祖先根的数据. (x <- read data) 读,
;;; (update-data [f e] ...) 写 (只在反应里): 写即更新, 运行时按新数据重启根 (PROPERTIES.md 4.4.1).
;;; 局部回卷 (edsl/FREER.md 21): #:rewind 的插件在依赖换了提供者时只撤到不再碰它的地方, 再从那里续上;
;;; JS 生成 freer 形式. 不能与 #:provide、#:export 同用. #:rewind 也算声明了 #:freer.
;;; freer 形式 (edsl/PRINCIPLES.md P8): try、par、(read k #:wait) 只能写在头部声明了 #:freer 的插件里, 这样的插件只在 fork 线上跑.
;;;
;;; 键卫生 (keys/, edsl/PROTOTYPE.md 10.18): #:provide 里的名字是私有的, 只给本插件 spawn 出的子孙用; 要给别的插件
;;; 用写进 #:export, 可以带优先级 [名字 n] (默认 0), 导出名有多个提供者时按优先级选, 并列即谁都不生效 (不是失败).
;;; 依赖分两种: #:inject 与 #:optional 是导出名; #:local 是祖先私有地提供的名字. 一个名字只能是一种依赖,
;;; 也只能是私有或导出之一; 端口不能写进 #:local、#:export.
;;;
;;; 平台 (edsl/PROTOTYPE.md 10.28): 生成器按一个目标平台跑解释 (sym.rkt 的 current-platform, 默认 linux).
;;; (platform-case [(win32) s ...] ... [else s ...]) 按目标平台选一组语句, 没有匹配的子句且没有 else 时生成失败;
;;; (define-plugin p #:platform (win32) ...) 的插件只在列出的平台上生成, spawn 了别的平台上的插件是链接期错误.
;;; 选择在生成时做, 输出里没有分支: 每个平台各得一张静态的图. 平台名只能是 linux、win32、darwin.
;;;
;;; 生成时的抽象 (edsl/PROTOTYPE.md 10.50, 实现在 gentime.rkt): 模块顶层还可以写 (define-template (t 参数 ...) 语句 ...) 与
;;; (define-literal 名字 (字面量 ...)). 语句的位置上 (t 实参 ...) 按语法代入展开 (卫生, 不许递归: 只能调用之前
;;; 定义的模板); (for-literal ([m 表]) 语句 ...) 对字面量表逐个代入; (case-literal m [(字面量 ...) 语句 ...] ... [else ...])
;;; 按字面量选一组语句. 都在展开期做完, 输出里没有模板; 展开出的语句照常过所有检查.
;;; (define-plugin-template (t 参数 ...) #:name (片段 ...) 选项与语句 ...) 是插件模板: 顶层的 (t 实参 ...) 展开成
;;; (define-plugin 拼成的名字 选项与语句 ...); 顶层也可以写 for-literal 与 case-literal. (spawn (片段 ...)) 按拼成的名字 spawn.
;;; 模板体里 (子形式 ...) 对其中的语句块参数逐个展开 (同 syntax-rules). (literal-append 片段 ...) 与
;;; (literal-join 分隔 片段 ...) 是拼成的字符串字面量, 片段是字符串、整数或名字 (取名字的文字).

(require (for-syntax (except-in racket/base raise-syntax-error) racket/list racket/string syntax/parse json racket/runtime-path)
         racket/stxparam "sym.rkt" "gentime.rkt" "parts.rkt")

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
;; 当前插件的 #:data: #f (没写)、'inherit 或字段名的列表
(define-syntax-parameter data-decl #f)
;; 当前插件的 #:config: #f (没写) 或 ((名字 类型 [默认值]) ...). 写了它, (read config) 读的是条目配置, 不是名叫 config 的键
(define-syntax-parameter config-decl #f)
;; 带作用域的反应里: 该作用域的端口表 (符号 -> jsexpr); 别处为 #f
(define-syntax-parameter in-scope #f)
;; 所在作用域能不能挂子插件 (端口表里作用域的 mount, edsl/PROTOTYPE.md 10.59): (mount p) 只能写在这样的作用域的 each 与 on #:scope 体里
(define-syntax-parameter in-scope-mount #f)
;; 插件头部声明了 #:freer 或 #:rewind (edsl/PRINCIPLES.md P8): 只有这样的插件能写 try、par、(read k #:wait)
(define-syntax-parameter freer-decl #f)
;; 依赖块 (edsl/PARTS.md 第 2 节, 展开在 parts.rkt):
;; part-names: 当前插件里已有的块名 (可变的表; 块名在一个插件里唯一, 嵌套的也算); no-part: 所在的语句不能写块时是它的名字
;; port-vars: 当前 fiber 从宿主端口读到的变量 ((变量 . 端口) ...); outer-port-vars: 外面各层的, 块里不能捕获它们
(define-syntax-parameter part-names #f)
(define-syntax-parameter no-part #f)
(define-syntax-parameter port-vars '())
(define-syntax-parameter outer-port-vars '())
;; 调用期读取 (edsl/PARTS.md 第 3 节): late-keys: 当前头部的 #:late; late-vars: 读它们得到的引用 (变量), 连同外面各层的;
;; block-name: 所在的块, 在插件体里为 #f
(define-syntax-parameter late-keys '())
(define-syntax-parameter late-vars '())
(define-syntax-parameter block-name #f)
(define-syntax (with-port stx)
  (syntax-parse stx
    [(_ x k body)
     #:when (port-spec #'k)
     #'(syntax-parameterize ([port-vars (cons (cons #'x 'k) (syntax-parameter-value #'port-vars))]) body)]
    [(_ x k body) #'body]))
(begin-for-syntax
  (define (freer-check! who stx)
    (unless (syntax-parameter-value #'freer-decl)
      (raise-syntax-error who (format "~a 只能写在头部声明了 #:freer 的插件里: 它只在 fork 线上跑, 通用线装插件时拒绝 (edsl/PRINCIPLES.md P8)" who) stx))))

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
  ;; 原语 (runtime/rt.js 的 prims, edsl/PRIMITIVES.md): 名字 -> 参数个数. 两个计时器的第一个参数是毫秒数,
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
  ;; 只能是 data (交给线程的 workerData)、limits (Worker 的 resourceLimits, 写成 record 字面量时字段只能是那四个, 字面量要是正数)
  ;; 与 crash.
  ;; tcp 同 listen, 只是不经 HTTP (每个连接交给处理器).
  ;; crash (process、connect、worker 的选项, edsl/PROTOTYPE.md 10.56) 写成字面量时要是布尔; connect 另有 reconnect, 写成 record
  ;; 字面量时字段只能是 delay 与 tries, 字面量要是正整数.
  ;; 客户端原语 (edsl/PROTOTYPE.md 10.60, runtime/dom.js): dom-node 要父选择器与标签, 选项可省 (attrs 写成 record 字面量时属性名不能
  ;; 以 on 开头, 字面量值要是字符串; text 字面量要是字符串); dom-listen 要目标 ("window" 或 "document")、事件名与处理器, 选项
  ;; capture、passive 是布尔; dom-watch 要选择器与处理器, 选项 childList、attributes、characterData、subtree 是布尔.
  ;; 选择器与事件名写成字面量时要是非空字符串, 标签要是元素名.
  ;; cell 不要参数, 或要一个引用 (取它的视图); cell-set 要单元格与服务. 平常不直接写, 由 #:late 展开得到 (edsl/PARTS.md 第 3 节)
  (define prims '((cell 0 1) (cell-set 2) (interval 2) (timeout 2) (process 2 3) (calls 0) (listen 2 3) (connect 1 2) (watch 2 3) (worker 1 2) (tcp 2 3)
                  (dom-node 2 3) (dom-listen 3 4) (dom-watch 2 3)))
  (define (check-nonempty! who what v)
    (define d (syntax-e v))
    (when (and (opt-literal? d) (not (and (string? d) (> (string-length d) 0))))
      (raise-syntax-error 'resource (format "~a 的~a要是非空字符串" who what) v)))
  (define ((check-bools who) f v)
    (define b (syntax-e v))
    (when (and (opt-literal? b) (not (boolean? b)))
      (raise-syntax-error 'resource (format "~a 的 ~a 要是布尔, 给了 ~a" who f b) v)))
  (define (opt-literal? v) (not (or (pair? v) (symbol? v))))
  (define (check-crash! who v)
    (define b (syntax-e v))
    (when (and (opt-literal? b) (not (boolean? b)))
      (raise-syntax-error 'resource (format "~a 的 crash 要是布尔, 给了 ~a" who b) v)))
  ;; 选项 record 字面量的检查: fields 是允许的字段名, check 对每个字段 (名字, 值) 再查
  (define (check-opts! who e fields [check void])
    (syntax-parse e
      #:datum-literals (record)
      [(record [f:id v] ...)
       (for ([f (syntax->list #'(f ...))] [v (syntax->list #'(v ...))])
         (unless (memq (syntax-e f) fields)
           (raise-syntax-error 'resource (format "~a 没有选项 ~a (有: ~a)" who (syntax-e f)
                                                 (string-join (map symbol->string fields) ", "))
                               f))
         (when (eq? (syntax-e f) 'crash) (check-crash! who v))
         (check (syntax-e f) v))]
      [_ (void)]))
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
       (when (= (length as) 3) (check-opts! "process" (caddr as) '(cwd env crash)))]
      [(listen tcp)
       (define port (syntax-e (car as)))
       (when (and (not (pair? port)) (not (symbol? port)) (not (and (exact-integer? port) (<= 0 port 65535))))
         (raise-syntax-error 'resource (format "~a 的端口要是 0 到 65535 的整数, 给了 ~a" (syntax-e p) port) (car as)))
       (when (= (length as) 3) (check-opts! (symbol->string (syntax-e p)) (caddr as) '(host)))]
      [(connect)
       (define url (syntax-e (car as)))
       (when (and (not (pair? url)) (not (symbol? url)) (not (and (string? url) (regexp-match? #rx"^wss?://" url))))
         (raise-syntax-error 'resource "connect 的 URL 要以 ws:// 或 wss:// 开头" (car as)))
       (when (= (length as) 2)
         (check-opts! "connect" (cadr as) '(timeout reconnect crash)
           (λ (f v)
             (case f
               [(timeout)
                (define ms (syntax-e v))
                (when (and (opt-literal? ms) (not (and (exact-integer? ms) (> ms 0))))
                  (raise-syntax-error 'resource (format "connect 的超时要是正整数毫秒, 给了 ~a" ms) v))]
               [(reconnect)
                (check-opts! "connect 的 reconnect" v '(delay tries)
                  (λ (g w)
                    (define n (syntax-e w))
                    (when (and (opt-literal? n) (not (and (exact-integer? n) (> n 0))))
                      (raise-syntax-error 'resource (format "connect 的 reconnect 的 ~a 要是正整数, 给了 ~a" g n) w))))]
               [else (void)]))))]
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
      [(dom-node)
       (check-nonempty! "dom-node" "父选择器" (car as))
       (define tag (syntax-e (cadr as)))
       (when (and (opt-literal? tag) (not (and (string? tag) (regexp-match? #rx"^[A-Za-z][A-Za-z0-9-]*$" tag))))
         (raise-syntax-error 'resource (format "dom-node 的标签要是元素名, 给了 ~a" tag) (cadr as)))
       (when (= (length as) 3)
         (check-opts! "dom-node" (caddr as) '(attrs text)
           (λ (f v)
             (case f
               [(text) (define t (syntax-e v))
                       (when (and (opt-literal? t) (not (string? t)))
                         (raise-syntax-error 'resource "dom-node 的 text 要是字符串" v))]
               [(attrs)
                (syntax-parse v
                  #:datum-literals (record)
                  [(record [a:id w] ...)
                   (for ([a (syntax->list #'(a ...))] [w (syntax->list #'(w ...))])
                     (when (regexp-match? #rx"^[oO][nN]" (symbol->string (syntax-e a)))
                       (raise-syntax-error 'resource
                         (format "dom-node 的属性 ~a 是行内处理器: 行为经载荷挂在节点句柄上" (syntax-e a)) a))
                     (define d (syntax-e w))
                     (when (and (opt-literal? d) (not (string? d)))
                       (raise-syntax-error 'resource (format "dom-node 的属性 ~a 要是字符串" (syntax-e a)) w)))]
                  [_ (void)])]))))]
      [(dom-listen)
       (define t (syntax-e (car as)))
       (when (and (opt-literal? t) (not (member t '("window" "document"))))
         (raise-syntax-error 'resource (format "dom-listen 的目标只能是 \"window\" 或 \"document\", 给了 ~s" t) (car as)))
       (check-nonempty! "dom-listen" "事件名" (cadr as))
       (when (= (length as) 4) (check-opts! "dom-listen" (cadddr as) '(capture passive) (check-bools "dom-listen")))]
      [(dom-watch)
       (check-nonempty! "dom-watch" "选择器" (car as))
       (when (= (length as) 3)
         (check-opts! "dom-watch" (caddr as) '(childList attributes characterData subtree) (check-bools "dom-watch")))]
      [(worker)
       (define p (syntax-e (car as)))
       (when (and (not (pair? p)) (not (symbol? p)) (not (and (string? p) (> (string-length p) 0))))
         (raise-syntax-error 'resource "worker 的脚本要是非空字符串 (相对 edsl/ 的路径)" (car as)))
       (when (= (length as) 2)
         (check-opts! "worker" (cadr as) '(data limits crash)
           (λ (f v)
             (when (eq? f 'limits)
               (check-opts! "worker 的 limits" v '(maxOldGenerationSizeMb maxYoungGenerationSizeMb codeRangeSizeMb stackSizeMb)
                 (λ (g w)
                   (define n (syntax-e w))
                   (when (and (opt-literal? n) (not (and (real? n) (> n 0))))
                     (raise-syntax-error 'resource (format "worker 的 limits 的 ~a 要是正数, 给了 ~a" g n) w))))))))]))
  (define (port-read! who k)
    (define spec (port-spec k))
    (when (and spec (not (hash-ref spec 'read #f)))
      (raise-syntax-error who (format "端口 ~a 不能 read" (syntax-e k)) k)))
  ;; 对象目标 (docs/extensions/LAYERS.md 2.5): methods 写成 record 字面量, 每个字段是对象的一个成员, 值是那个成员的一层,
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
          ;; 相对声明 (docs/extensions/LAYERS.md 2.6): 标记的列表; 写成字面量时每一项都要是字符串
          (syntax-parse v
            #:datum-literals (list)
            [(list t ...)
             (for ([t (syntax->list #'(t ...))])
               (define d (syntax-e t))
               (unless (or (string? d) (pair? d) (symbol? d))
                 (raise-syntax-error 'put (format "层目标 ~a 的 ~a 要是标记 (字符串) 的列表" (syntax-e k) (syntax-e f)) t)))]
            [_ (when lit? (raise-syntax-error 'put (format "层目标 ~a 的 ~a 要写成 (list ...)" (syntax-e k) (syntax-e f)) v))])]
         [else (void)]))]))

;; 层的 sig (接口要求, docs/research/layers-advice.md 课题 A): 写成 record 字面量时, 目标要声明了 sig, 且字面量字段与之相同.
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

(provide (rename-out [module-begin #%module-begin] [top-for-literal for-literal] [top-case-literal case-literal])
         define-plugin define-template define-literal define-plugin-template)

;; 贡献键 (edsl/PROTOTYPE.md 10.19): 对 EDSL 键的 put 写成 record 字面量时, 检查贡献的字段. tag 由运行时填, 不能写;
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
    [(_ form ...) #'(#%module-begin form ... (finish-plugins))]))

;; 插件的名字: 插件模板与顶层的 for-literal 展开之后才知道有哪些插件, 所以由 define-plugin 展开时记下 (模块展开
;; 是逐个顶层形式做的, 每个模块的展开期状态是新的), 模块末尾的 finish-plugins 取出
(begin-for-syntax (define plugin-names '()))
(define-syntax (finish-plugins stx)
  (with-syntax ([(name ...) (map syntax-local-introduce (reverse plugin-names))])
    #'(begin (define plugins (complete-parts (filter on-platform? (list name ...)))) (provide plugins name ...))))

(define-syntax (define-plugin stx)
  (syntax-parse stx
    [(_ name:id
        (~alt (~optional (~seq #:host h:id))
              (~optional (~seq #:platform (pf:id ...)))
              (~optional (~seq #:inject (i:id ...)))
              (~optional (~seq #:local (l:id ...)))
              (~optional (~seq #:optional (o:id ...)))
              (~optional (~seq #:late (lt:id ...)))
              (~optional (~seq #:provide (p:id ...)))
              (~optional (~seq #:export ((~or* x:id [x:id xp:nat]) ...)))
              (~optional (~seq #:data dspec))
              (~optional (~seq #:config cspec))
              (~optional (~and rw #:rewind))
              (~optional (~and fr #:freer)))
        ...
        body ...)
     (set! plugin-names (cons (syntax-local-introduce #'name) plugin-names))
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
     (define ids-late (or (attribute lt) '()))
     (check-late! 'define-plugin ids-late ports)
     (dup-check! "依赖" (list (ids 'i) (ids 'l) (ids 'o) ids-late))
     (dup-check! "提供的名字" (list (ids 'p) (ids 'x)))
     (define prios (for/list ([xp (or (attribute xp) '())]) (and xp (syntax-e xp))))
     (for ([f (or (attribute pf) '())]) (check-platform! f))
     (define dat (and (attribute dspec) (parse-data #'dspec)))
     (define cfg (and (attribute cspec) (parse-config #'cspec)))
     (when cfg
       (for* ([g (list ids-i ids-l ids-o ids-p ids-x)] [k g] #:when (eq? (syntax-e k) 'config))
         (raise-syntax-error 'define-plugin "写了 #:config, (read config) 就是读条目配置, 不能再有名叫 config 的键" k)))
     (with-syntax ([(i ...) (ids 'i)]
                   [dat dat]
                   [cfg cfg]
                   [dnames (cond [(not dat) #f] [(eq? dat 'inherit) 'inherit] [else (map car dat)])]
                   [(l ...) (ids 'l)]
                   [(o ...) (ids 'o)]
                   [(lt ...) ids-late]
                   [(p ...) (ids 'p)]
                   [(x ...) (ids 'x)]
                   [(xn ...) (map (λ (n) (or n 0)) prios)]
                   [host (and (attribute h) (symbol->string (syntax-e #'h)))]
                   [(port ...) (for/list ([k (append (ids 'i) (ids 'o))] #:when (hash-ref ports (syntax-e k) #f)) k)]
                   [ports ports]
                   [scopes scopes]
                   [(pfs ...) (map (λ (f) (symbol->string (syntax-e f))) (or (attribute pf) '()))]
                   [wrap (if (attribute pf) #'with-platforms #'begin0)]
                   [rewind? (and (attribute rw) #t)]
                   [freer? (and (or (attribute rw) (attribute fr)) #t)])
       #`(define name
          (plugin-at
          (plugin-with-rewind
          (plugin-with-data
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
                     (syntax-parameterize ([declared (list '(i ...) '(o ...) '(p ... x ...) 'ports 'scopes '(l ...))]
                                           [data-decl 'dnames]
                                           [config-decl 'cfg]
                                           [freer-decl freer?]
                                           [late-keys '(lt ...)]
                                           [part-names (make-hasheq)])
                       (stmts body ...))))
           '(pfs ...))
          'dat)
          'rewind?)
          '#,(or (loc-of stx) #f))))]))

;; #:data 的展开期检查 (edsl/PERSIST.md 3.1): 'inherit, 或 ((名字 类型 默认值) ...), 名字是字符串, 默认值是 jsexpr 式的
;; 字面量 (列表是 Racket 的表), 与类型相符
(begin-for-syntax
  (define (data-type t)
    (syntax-parse t
      #:datum-literals (int string bool list)
      [int 'int] [string 'string] [bool 'bool]
      [(list string) '(list string)] [(list int) '(list int)]
      [_ (raise-syntax-error 'define-plugin "数据的类型只能是 int、string、bool、(list string)、(list int)" t)]))
  (define (data-default ty v)
    (define (bad) (raise-syntax-error 'define-plugin (format "默认值与类型 ~a 不符" ty) v))
    (define (scalar ty d)
      (case ty
        [(int) (if (exact-integer? d) d (bad))]
        [(string) (if (string? d) d (bad))]
        [(bool) (if (boolean? d) d (bad))]))
    (if (pair? ty)
        (syntax-parse v
          #:datum-literals (list)
          [(list e ...) (for/list ([e (syntax->list #'(e ...))]) (scalar (cadr ty) (syntax-e e)))]
          [_ (bad)])
        (scalar ty (syntax-e v))))
  (define (parse-data d)
    (syntax-parse d
      #:datum-literals (inherit)
      [inherit 'inherit]
      [([f:id t v] ...)
       (define seen (make-hasheq))
       (for/list ([f (syntax->list #'(f ...))] [t (syntax->list #'(t ...))] [v (syntax->list #'(v ...))])
         (when (hash-ref seen (syntax-e f) #f) (raise-syntax-error 'define-plugin (format "数据字段 ~a 写了两次" (syntax-e f)) f))
         (hash-set! seen (syntax-e f) #t)
         (define ty (data-type t))
         (list (symbol->string (syntax-e f)) ty (data-default ty v)))]
      [_ (raise-syntax-error 'define-plugin "#:data 写成 ([字段 类型 默认值] ...) 或 inherit" d)]))
  ;; #:config 的展开期检查: ((名字 类型 [默认值]) ...), 没有默认值的必填
  (define (parse-config d)
    (define seen (make-hasheq))
    (define (field f t)
      (when (hash-ref seen (syntax-e f) #f) (raise-syntax-error 'define-plugin (format "配置字段 ~a 写了两次" (syntax-e f)) f))
      (when (eq? (syntax-e f) 'edslData) (raise-syntax-error 'define-plugin "配置字段 edslData 留给持久数据" f))
      (hash-set! seen (syntax-e f) #t)
      (data-type t))
    (syntax-parse d
      [(c ...+)
       (for/list ([c (syntax->list #'(c ...))])
         (syntax-parse c
           [(f:id t) (list (symbol->string (syntax-e #'f)) (field #'f #'t))]
           [(f:id t v) (let ([ty (field #'f #'t)]) (list (symbol->string (syntax-e #'f)) ty (data-default ty #'v)))]
           [_ (raise-syntax-error 'define-plugin "配置字段写成 [字段 类型] 或 [字段 类型 默认值]" c)]))]
      [_ (raise-syntax-error 'define-plugin "#:config 写成 ([字段 类型] [字段 类型 默认值] ...)" d)]))
  ;; (read config) 的请求, 写成表达式: 类型的名字同 rt.js 的 dataTypeOk
  (define (config-request fields)
    (define (lit v) (if (list? v) #`(list #,@(map lit v)) v))
    #`(record [kind "pluginConfig"]
              [fields (list #,@(for/list ([f fields])
                                 (define ty (cadr f))
                                 #`(list #,(car f) #,(if (pair? ty) (format "list ~a" (cadr ty)) (symbol->string ty))
                                         #,@(map lit (cddr f)))))])))

;; 源码位置 (source map, edsl/EDSL.md 7): 每条语句包一层 (at/r 位置 repr), 位置是 (源文件 行 列)
(begin-for-syntax
  ;; 宏模板里重建的语句 (如 (stmts (when c s ...) rest ...)) 带的是本文件的位置, 不算: 外层那条用户写的语句已经记下
  (define self (syntax-source #'here))
  (define (loc-of s)
    (define src (syntax-source s))
    (and (syntax-line s) (path? src) (not (equal? src self))
         (list (path->string src) (syntax-line s) (syntax-column s)))))

;; 依赖块的展开期检查 (edsl/PARTS.md 2.5)
(begin-for-syntax
  ;; 块名 (字符串); 位置与重名在这里查
  (define (part-name! pt nm)
    (when (syntax-parameter-value #'reacting?)
      (raise-syntax-error 'part "依赖块不能写在 on、each 的体里: 捕获的变量要 provide 给块, 反应里不能提供键 [I2 反应不改冻结部分]" pt))
    (define np (syntax-parameter-value #'no-part))
    (when np (raise-syntax-error 'part (format "依赖块不能写在 ~a 里 (实现范围, edsl/PARTS.md 2.5)" np) pt))
    (define id (plugin-name-of nm nm))
    (define s (symbol->string (syntax-e id)))
    (when (regexp-match? #rx"[/%]" s)
      (raise-syntax-error 'part (format "块名 ~a 里不能有 / 或 %: 全名写成 外层/块名" s) nm))
    (define names (syntax-parameter-value #'part-names))
    (when (hash-ref names (syntax-e id) #f)
      (raise-syntax-error 'part (format "这个插件里已经有叫 ~a 的块 (嵌套的也算)" s) nm))
    (hash-set! names (syntax-e id) #t)
    s)
  ;; #:late 的键: 第一版只能是能读的宿主端口 (edsl/PARTS.md 第 5 节)
  (define (check-late! who ks ports)
    (for ([k ks])
      (define spec (hash-ref ports (syntax-e k) #f))
      (cond
        [(not spec)
         (raise-syntax-error who (format (string-append "#:late 只能写宿主端口, ~a 不是: 导出名要外层也声明成依赖, 它变了外层照样重载 "
                                                        "(实现范围, edsl/PARTS.md 第 5 节)") (syntax-e k)) k)]
        [(or (not (hash-ref spec 'read #f)) (hash-ref spec 'layer #f))
         (raise-syntax-error who (format "端口 ~a 不能 read, 写进 #:late 没有用" (syntax-e k)) k)])))
  ;; 头部与体: (values inject optional late 语句), 四样都是语法的列表
  (define (part-header more)
    (define ports (list-ref (syntax-parameter-value #'declared) 3))
    (let loop ([m more] [inj #f] [opt #f] [late #f])
      (define kw (and (pair? m) (syntax-e (car m))))
      (cond
        [(not (keyword? kw))
         (define i (or inj '())) (define o (or opt '())) (define lt (or late '()))
         (check-late! 'part lt ports)
         (define seen (make-hasheq))
         (for ([k (append i o lt)])
           (when (hash-ref seen (syntax-e k) #f)
             (raise-syntax-error 'part (format "依赖 ~a 写了两次" (syntax-e k)) k))
           (hash-set! seen (syntax-e k) #t))
         (for ([k o] #:when (hash-ref (hash-ref ports (syntax-e k) (hasheq)) 'layer #f))
           (raise-syntax-error 'part (format "层目标 ~a 由所有者持有, 总在场, 只能写进 #:inject" (syntax-e k)) k))
         (when (null? m) (raise-syntax-error 'part "依赖块里没有语句" (if (pair? more) (last more) #'part)))
         (values i o lt m)]
        [(memq kw '(#:inject #:optional #:late))
         (define ks (and (pair? (cdr m)) (syntax->list (cadr m))))
         (unless (and ks (andmap identifier? ks)) (raise-syntax-error 'part (format "~a 后面要写键的列表 (k ...)" kw) (car m)))
         (when (case kw [(#:inject) inj] [(#:optional) opt] [else late]) (raise-syntax-error 'part (format "~a 写了两次" kw) (car m)))
         (case kw
           [(#:inject) (loop (cddr m) ks opt late)]
           [(#:optional) (loop (cddr m) inj ks late)]
           [else (loop (cddr m) inj opt ks)])]
        [else
         (raise-syntax-error 'part (format (string-append "依赖块的头部只有 #:inject、#:optional 与 #:late, 没有 ~a: 需要它的写成独立的插件, "
                                                          "用 spawn 装上 (edsl/PARTS.md 2.5)")
                                           kw)
                             (car m))]))))

;; 语句序列 -> 程序: 第一条语句记下位置, 其余照 stmts1
(define-syntax (stmts stx)
  (syntax-parse stx
    [(_) #'(stmts1)]
    [(_ s0 rest ...)
     (define loc (loc-of #'s0))
     ;; 叶子语句 (put、provide、resource、ext) 里不再有生成时的代入, 先把 literal-append/literal-join 折成字面量,
     ;; 端口形状等检查看到的就是字面量
     (define leaf?
       (syntax-parse #'s0
         #:datum-literals (put provide resource emit <- read world)
         [((~or put provide resource emit) . _) #t]
         [(_ <- resource . _) #t]
         [(_ <- read (world . _) . _) #t]
         [_ #f]))
     (with-syntax ([s (if leaf? (fold-literals #'s0) #'s0)])
       (if loc
           (with-syntax ([loc loc]) #'(at/r 'loc (stmts1 s rest ...)))
           #'(stmts1 s rest ...)))]))

(define-syntax (stmts1 stx)
  (syntax-parse stx
    #:datum-literals (<- read read? ext observe entry data world update-data put provide spawn mount on emit resource when if fail platform-case
                      for-literal case-literal part try else loop par await)
    [(_) #'(done/r)]
    ;; 生成时的抽象 (edsl/PROTOTYPE.md 10.50): 展开成语句, 接在 rest 前面
    [(_ (for-literal ([m:id src]) s ...) rest ...)
     (define body (syntax->list #'(s ...)))
     (with-syntax ([(s* ...) (append* (for/list ([v (literal-values #'src)])
                                         (for/list ([b body]) (subst b (list (cons #'m (cons 'one v))) #f))))])
       #'(stmts s* ... rest ...))]
    [(_ (case-literal v c ...) rest ...)
     (unless (literal? (syntax-e #'v))
       (raise-syntax-error 'case-literal "要选的不是字面量: 只能按生成时的字面量 (for-literal 的变量、模板的实参) 选" #'v))
     (define chosen
       (for/or ([c (syntax->list #'(c ...))])
         (syntax-parse c
           #:datum-literals (else)
           [(else s ...) (syntax->list #'(s ...))]
           [((l ...) s ...)
            (for ([l (syntax->list #'(l ...))])
              (unless (literal? (syntax-e l)) (raise-syntax-error 'case-literal "子句里只能写字面量" l)))
            (and (member (syntax-e #'v) (map syntax-e (syntax->list #'(l ...)))) (syntax->list #'(s ...)))])))
     (unless chosen
       (raise-syntax-error 'case-literal (format "~s 没有匹配的子句, 也没有 else" (syntax-e #'v)) #'v))
     (with-syntax ([(s* ...) chosen]) #'(stmts s* ... rest ...))]
    [(_ (platform-case c ...)) #'(platform-sel c ...)]
    [(_ (platform-case c ...) rest ...+) #'(seq/r (platform-sel c ...) (stmts rest ...))]
    ;; 读 (edsl/PRINCIPLES.md P2): 只有一个形式 (x <- read 来源 [策略]). 来源是键、(world e)、entry 或 data;
    ;; 键的缺席策略由头部决定 (#:optional 的键读到"缺席"值), 读的地方只能改成 #:wait; (world e) 可以加 #:live.
    ;; AST 照旧分 read、read?、await、ext、observe、entry、data: 它们是演算里不同的步.
    ;; 实例条目 (edsl/PROTOTYPE.md 10.49): 只在带作用域的子 fiber 里, 那里条目键是依赖, 总在场
    [(_ (x:id <- read (~and e entry)) rest ...)
     (unless (syntax-parameter-value #'in-scope)
       (raise-syntax-error 'read "(read entry) 只能写在 each 或 on #:scope 的体里 (别处没有所在的实例)" #'e))
     #'(entry/r (λ (x) (stmts rest ...)))]
    ;; 持久数据 (edsl/PERSIST.md): 读要有 #:data; 写只在反应里, 字段要声明过 (inherit 的子插件不知道字段, 由链接期查)
    [(_ (x:id <- read (~and e data)) rest ...)
     (unless (syntax-parameter-value #'data-decl)
       (raise-syntax-error 'read "(read data) 要求插件有 #:data 声明" #'e))
     #'(data/r (λ (x) (stmts rest ...)))]
    ;; 条目配置: 头部有 #:config 时才是它, 否则 config 照旧是键名
    [(_ (x:id <- read config:id) rest ...)
     #:when (and (eq? (syntax-e #'config) 'config) (syntax-parameter-value #'config-decl))
     (with-syntax ([req (config-request (syntax-parameter-value #'config-decl))])
       #'(ext/r (expr req) (λ (x) (stmts rest ...))))]
    [(_ (x:id <- read config:id) rest ...)
     #:when (and (eq? (syntax-e #'config) 'config)
                 (not (for/or ([ks (syntax-parameter-value #'declared)]) (and (list? ks) (memq 'config ks)))))
     (raise-syntax-error 'read "(read config) 要求插件有 #:config 声明" #'config)]
    ;; 外部读取 (errors/Async.v 的 EExt, edsl/PROTOTYPE.md 10.20): 向外部世界问请求 e, x 绑定回答 (只能交给组合子)
    [(_ (x:id <- read (world e)) rest ...)
     #'(ext/r (expr e) (λ (x) (stmts rest ...)))]
    ;; 持续的外部读取 (edsl/PROTOTYPE.md 10.58): 世界通知回答变了时重新问
    [(_ (x:id <- read (world e) (~datum #:live)) rest ...)
     #'(ext/r (expr e) (λ (x) (stmts rest ...)) #t)]
    ;; 调用期读取 (edsl/PARTS.md 第 3 节): 展开成一个单元格与一个往里放服务的块, 块再由 parts.rkt 展开
    [(_ (~and st (x:id <- read k:id . more)) rest ...)
     #:when (memq (syntax-e #'k) (syntax-parameter-value #'late-keys))
     (define kn (syntax-e #'k))
     (unless (null? (syntax-e #'more))
       (raise-syntax-error 'read (format "~a 在 #:late 里: 它在不在都不影响加载, 没有别的策略可选" kn) #'st))
     (when (syntax-parameter-value #'reacting?)
       (raise-syntax-error 'read (format "调用期的键 ~a 要在启动程序里读, 处理器里直接用得到的引用 [I2 反应不改冻结部分]" kn) #'st))
     (define np (syntax-parameter-value #'no-part))
     (when np (raise-syntax-error 'read (format "调用期的键 ~a 不能在 ~a 里读 (实现范围, edsl/PARTS.md 2.5)" kn np) #'st))
     (define blk (syntax-parameter-value #'block-name))
     (define nm (string->symbol (if blk (format "~a-late-~a" blk kn) (format "late-~a" kn))))
     (when (hash-ref (syntax-parameter-value #'part-names) nm #f)
       (raise-syntax-error 'read (format "调用期的键 ~a 读了两次 (或者已有叫 ~a 的块): 读一次, 各处用同一个引用" kn nm) #'st))
     (with-syntax ([pt (with-syntax ([nm (datum->syntax #'st nm #'st)]
                                     [rd (syntax/loc #'st (v <- read k))]
                                     [wr (syntax/loc #'st (resource cell-set x v))])
                         (syntax/loc #'st (part nm #:inject (k) rd wr)))])
       #'(resource/r 'cell '()
                     (λ (x) (syntax-parameterize ([late-vars (cons #'x (syntax-parameter-value #'late-vars))])
                              (stmts pt rest ...)))))]
    ;; 加载中途等待 (edsl/FREER.md 26): 读可选键 k, 它不在时停下等它出现
    [(_ (x:id <- read k:id (~and w (~datum #:wait))) rest ...)
     (freer-check! '#:wait #'w)
     (check-key! 'read #'k '(optional))
     #'(await/r (symbol->string 'k) (λ (x) (with-port x k (stmts rest ...))))]
    ;; 可选键: 读到它的冻结部分或"缺席", 用 (present? x) 区分
    [(_ (x:id <- read k:id) rest ...)
     #:when (memq (syntax-e #'k) (cadr (syntax-parameter-value #'declared)))
     (port-read! 'read #'k)
     #'(read?/r (symbol->string 'k) (λ (x) (with-port x k (stmts rest ...))))]
    [(_ (x:id <- read k:id) rest ...)
     (check-key! 'read #'k '(inject local provide optional))
     (port-read! 'read #'k)
     #'(read/r (symbol->string 'k) (λ (x) (with-port x k (stmts rest ...))))]
    ;; 旧的读形式 (2026-12-27 以前): 报错, 指出新写法
    [(_ (x:id <- (~and h (~or read? await ext observe)) a) rest ...)
     (raise-syntax-error (syntax-e #'h)
                         (case (syntax-e #'h)
                           [(read?) "读可选键写成 (x <- read k): 缺席策略由 #:optional 决定 (edsl/PRINCIPLES.md P2)"]
                           [(await) "等可选键写成 (x <- read k #:wait) (edsl/PRINCIPLES.md P2)"]
                           [(ext) "外部读取写成 (x <- read (world e)) (edsl/PRINCIPLES.md P2)"]
                           [(observe) "持续的外部读取写成 (x <- read (world e) #:live) (edsl/PRINCIPLES.md P2)"])
                         #'h)]
    [(_ (x:id <- (~and h (~or entry data))) rest ...)
     (raise-syntax-error (syntax-e #'h) (format "写成 (x <- read ~a) (edsl/PRINCIPLES.md P2)" (syntax-e #'h)) #'h)]
    [(_ ((~and u update-data) [f:id e] ...+) rest ...)
     (define dd (syntax-parameter-value #'data-decl))
     (unless dd (raise-syntax-error 'update-data "插件没有 #:data 声明" #'u))
     (unless (syntax-parameter-value #'reacting?)
       (raise-syntax-error 'update-data "update-data 只能写在反应里 (写即重启根, 启动程序里写会自己重启自己) [I3 不自反馈]" #'u))
     (when (list? dd)
       (for ([f (syntax->list #'(f ...))] #:unless (member (symbol->string (syntax-e f)) dd))
         (raise-syntax-error 'update-data (format "数据没有字段 ~a" (syntax-e f)) f)))
     #'(update-data/r (expr (record [f e] ...)) (stmts rest ...))]
    [(_ (put k:id e) rest ...)
     #:when (scope-port-spec #'k)
     (port-put! #'k #'e (scope-port-spec #'k))
     #'(put/r (symbol->string 'k) (expr e) (stmts rest ...))]
    [(_ (put k:id e) rest ...)
     (define sc (scope-port-elsewhere #'k))
     (when sc
       (raise-syntax-error 'put (format "端口 ~a 只能在 #:scope ~a 的反应里 put" (syntax-e #'k) sc) #'k))
     ;; 可选键也可以 put: 分析器要求它在 (if (present? x) ...) 的 then 分支里, x 由 read 读的正是这个键
     (check-key! 'put #'k '(inject local provide optional))
     (port-put! #'k #'e)
     (unless (port-spec #'k) (contrib-check! #'e))
     #'(put/r (symbol->string 'k) (expr e) (stmts rest ...))]
    [(_ (provide k:id e) rest ...)
     (when (syntax-parameter-value #'reacting?)
       (raise-syntax-error 'provide "反应中不能提供键 [I2 反应不改冻结部分]" #'k))
     (when (port-spec #'k)
       (raise-syntax-error 'provide (format "端口 ~a 由宿主提供, 不能 provide" (syntax-e #'k)) #'k))
     (check-key! 'provide #'k '(provide))
     #'(provide/r (symbol->string 'k) (expr e) (stmts rest ...))]
    [(_ (spawn (~and nm (f ...+))) rest ...)
     (with-syntax ([c (plugin-name-of #'nm #'nm)]) #'(spawn/r c (stmts rest ...)))]
    [(_ (spawn c:id) rest ...)
     #'(spawn/r c (stmts rest ...))]
    ;; 挂进作用域实例的上下文 (edsl/PROTOTYPE.md 10.59)
    [(_ (mount nm) rest ...)
     (unless (syntax-parameter-value #'in-scope-mount)
       (raise-syntax-error 'mount
         (if (syntax-parameter-value #'in-scope)
             "所在的作用域不能挂子插件 (端口表里它的 mount 不为真)"
             "mount 只能写在 each 或 on #:scope 的体里 (别处没有可挂的实例)")
         #'nm))
     (with-syntax ([c (if (identifier? #'nm) #'nm (plugin-name-of #'nm #'nm))])
       #'(spawn/r c (stmts rest ...) #t))]
    [(_ (on ev:str (x:id) #:scope s:id e body ...) rest ...)
     (define d (syntax-parameter-value #'declared))
     (define sc (hash-ref (list-ref d 4) (syntax-e #'s) #f))
     (unless sc (raise-syntax-error 'on (format "宿主没有作用域 ~a (要 #:host 且端口表的 scopes 中有它)" (syntax-e #'s)) #'s))
     (with-syntax ([sports (hash-ref sc 'ports)]
                   [mnt (eq? (hash-ref sc 'mount #f) #t)]
                   [(pn ...) (sort (map symbol->string (hash-keys (hash-ref sc 'ports))) string<?)])
       #'(on/r 'ev (λ (x) (syntax-parameterize ([reacting? #t] [in-scope 'sports] [in-scope-mount mnt]) (stmts body ...)))
               (stmts rest ...)
               (list (symbol->string 's) (λ (x) (expr e)) (list pn ...))))]
    [(_ (each s:id (x:id) body ...) rest ...)
     (define d (syntax-parameter-value #'declared))
     (define sc (hash-ref (list-ref d 4) (syntax-e #'s) #f))
     (unless sc (raise-syntax-error 'each (format "宿主没有作用域 ~a (要 #:host 且端口表的 scopes 中有它)" (syntax-e #'s)) #'s))
     (with-syntax ([sports (hash-ref sc 'ports)]
                   [mnt (eq? (hash-ref sc 'mount #f) #t)]
                   [(pn ...) (sort (map symbol->string (hash-keys (hash-ref sc 'ports))) string<?)])
       ;; 借 on/r 的口子: 事件为 #f 即 each, 作用域没有 of
       #'(on/r #f (λ (x) (syntax-parameterize ([reacting? #t] [in-scope 'sports] [in-scope-mount mnt]) (stmts body ...)))
               (stmts rest ...)
               (list (symbol->string 's) #f (list pn ...))))]
    [(_ (on ev:str (x:id) body ...) rest ...)
     #'(on/r 'ev (λ (x) (syntax-parameterize ([reacting? #t] [in-scope #f] [in-scope-mount #f]) (stmts body ...)))
             (stmts rest ...)
             #f)]
    ;; 发出事件 (edsl/EDSL.md 第 18 节): 事件名是字面量 (链接期按名字查事件环), 载荷是值, 运行时冻结
    [(_ (emit ev:str e) rest ...)
     #'(emit/r 'ev (expr e) (stmts rest ...))]
    [(_ (x:id <- resource p:id e ...) rest ...)
     (check-prim! #'p #'(e ...))
     #'(resource/r 'p (list (arg e) ...) (λ (x) (stmts rest ...)))]
    [(_ (resource p:id e ...) rest ...)
     (check-prim! #'p #'(e ...))
     #'(resource/r 'p (list (arg e) ...) (λ (_) (stmts rest ...)))]
    [(_ (x:id <- resource path:str e ...) rest ...)
     #'(resource/r 'path (list (arg e) ...) (λ (x) (stmts rest ...)))]
    [(_ (resource path:str e ...) rest ...)
     #'(resource/r 'path (list (arg e) ...) (λ (_) (stmts rest ...)))]
    [(_ (fail m:str)) #'(fail/r 'm)]
    [(_ (when c s ...)) #'(if/r (expr c) (stmts s ...) (done/r))]
    [(_ (when c s ...) rest ...+) #'(seq/r (stmts (when c s ...)) (stmts rest ...))]
    [(_ (if c (s ...) (t ...))) #'(if/r (expr c) (stmts s ...) (stmts t ...))]
    [(_ (if c (s ...) (t ...)) rest ...+) #'(seq/r (stmts (if c (s ...) (t ...))) (stmts rest ...))]
    ;; 局部 catch (edsl/FREER.md 22): 主体中途失败时撤到 try 之前, 改走 else 的语句
    [(_ (~and t (try (s ...) (else h ...))))
     (freer-check! 'try #'t)
     #'(syntax-parameterize ([no-part 'try]) (try/r (stmts s ...) (stmts h ...)))]
    ;; 有界循环 (edsl/FREER.md 24): 对列表 e 的每一项 x 走 s ..., 上界 n 是正的整数常量
    [(_ (loop (x:id e) #:max n:exact-positive-integer s ...)) #'(loop/r (expr e) 'n (λ (x) (syntax-parameterize ([no-part 'loop]) (stmts s ...))))]
    [(_ (~and t (loop . _)) rest ...+) #'(seq/r (stmts t) (stmts rest ...))]
    ;; 原样交回 try 语句 (而不是重新拼一个), 它的源码位置才留得住 (生成的 I.try 行要指回它)
    [(_ (~and t (try (s ...) (else h ...))) rest ...+) #'(seq/r (stmts t) (stmts rest ...))]
    ;; fiber 内的并发 (edsl/FREER.md 25): 至少两个分支, 交错着走, 全走完再往下; 分支里绑定的名字出不了分支
    [(_ (~and pp (par (s ...) (t ...) ...+)))
     (freer-check! 'par #'pp)
     #'(syntax-parameterize ([no-part 'par]) (par/r (list (stmts s ...) (stmts t ...) ...)))]
    [(_ (~and p (par . _)) rest ...+) #'(seq/r (stmts p) (stmts rest ...))]
    ;; 依赖块 (edsl/PARTS.md 第 2 节): 一段有自己依赖的程序, 直接用外面的变量. 名字同 spawn, 可以写成片段 (f ...)
    [(_ (~and pt (part nm more ...)) rest ...)
     (define name (part-name! #'pt #'nm))
     (define-values (inj opt late body) (part-header (syntax->list #'(more ...))))
     (define d (syntax-parameter-value #'declared))
     (define ports (list-ref d 3))
     (with-syntax ([name name] [(i ...) inj] [(o ...) opt] [(lt ...) late] [(s ...) body]
                   [ports ports] [scopes (list-ref d 4)]
                   [(port ...) (for/list ([k (append inj opt)] #:when (hash-ref ports (syntax-e k) #f)) k)]
                   [loc (loc-of #'pt)])
       #'(part/r 'name (list (symbol->string 'i) ...) (list (symbol->string 'o) ...) (list (symbol->string 'port) ...) 'loc
                 (λ ()
                   (syntax-parameterize ([declared (list '(i ...) '(o ...) '() 'ports 'scopes '())]
                                         [data-decl #f]
                                         [config-decl #f]
                                         [late-keys '(lt ...)]
                                         [block-name 'name]
                                         [outer-port-vars (append (syntax-parameter-value #'port-vars)
                                                                  (syntax-parameter-value #'outer-port-vars))]
                                         [port-vars '()])
                     (stmts s ...)))
                 (stmts rest ...)))]
    [(_ (~and pt (part . _)) rest ...)
     (raise-syntax-error 'part "依赖块写成 (part 名字 #:inject (k ...) #:optional (k ...) #:late (k ...) 语句 ...)" #'pt)]
    ;; 模板调用 (edsl/PROTOTYPE.md 10.50)
    [(_ (~and call (t:id a ...)) rest ...)
     #:when (template-ref #'t)
     (with-syntax ([(s* ...) (expand-template (template-ref #'t) #'call)]) #'(stmts s* ... rest ...))]
    [(_ (t:id . _) rest ...)
     #:when (ptmpl? (syntax-local-value #'t (λ () #f)))
     (raise-syntax-error (syntax-e #'t) "插件模板只能写在模块顶层" #'t)]
    [(_ s rest ...) (raise-syntax-error 'stmts "不是这门语言的语句 (也不是之前定义的模板的调用)" #'s)]))

;; 交给载荷的参数: 同 expr, 另外可以是调用期引用, 或含有它的 record、list
(define-syntax (arg stx)
  (syntax-parse stx
    #:datum-literals (record list)
    [(_ x:id)
     #:when (for/or ([v (syntax-parameter-value #'late-vars)]) (free-identifier=? v #'x))
     #'(var/r 'x x)]
    [(_ (record [k:id e] ...)) #'(record/r (list (cons (symbol->string 'k) (arg e)) ...))]
    [(_ (list e ...)) #'(list/r (list (arg e) ...))]
    [(_ e) #'(expr e)]))

;; 表达式 -> repr. 变量只能是 <- 或 on 绑定的 repr.
(define-syntax (expr stx)
  (syntax-parse stx
    #:datum-literals (field record present? js eq? not list literal-append literal-join)
    [(_ (~and e ((~or literal-append literal-join) . _))) (with-syntax ([v (fold-literals #'e)]) #'(lit/r 'v))]
    [(_ v:str) #'(lit/r 'v)]
    [(_ v:exact-integer) #'(lit/r 'v)]
    [(_ v:boolean) #'(lit/r 'v)]
    [(_ x:id)
     (define port (for/first ([pv (syntax-parameter-value #'outer-port-vars)] #:when (free-identifier=? (car pv) #'x)) (cdr pv)))
     (when port
       (raise-syntax-error 'part (format (string-append "~a 是外层从端口 ~a 读到的服务, 块里不能直接用: 在块的头部声明 #:inject (~a) 或 "
                                                        "#:optional (~a), 在块里再读一次, 依赖才是这一块自己的 (edsl/PARTS.md 2.3)")
                                         (syntax-e #'x) port port port)
                           #'x))
     (when (for/or ([v (syntax-parameter-value #'late-vars)]) (free-identifier=? v #'x))
       (raise-syntax-error 'read (format (string-append "~a 是调用期引用, 只能交给载荷 (js 或 resource 的参数, 可以写在其中的 record、list 里): "
                                                        "程序看不到服务此刻在不在, 加载的结果才与它无关 (edsl/PARTS.md 3.1)") (syntax-e #'x)) #'x))
     #'(var/r 'x x)]
    [(_ (field e f:id)) #'(field/r (expr e) (symbol->string 'f))]
    [(_ (record [k:id e] ...)) #'(record/r (list (cons (symbol->string 'k) (expr e)) ...))]
    [(_ (list e ...)) #'(list/r (list (expr e) ...))]
    [(_ (present? e)) #'(present/r (expr e))]
    [(_ (js path:str e ...)) #'(js/r 'path (list (arg e) ...))]
    [(_ (eq? a b)) #'(eq/r (expr a) (expr b))]
    [(_ (not a)) #'(not/r (expr a))]
    ;; 别的写法 (宿主语言的函数、没有绑定的名字以外的形式) 报在用户写的表达式上, 而不是这里
    [(_ e) (raise-syntax-error 'expr
                               (string-append "不是这门语言的表达式: 只有字面量、<- 或 on 绑定的名字, 以及 field、record、list、"
                                              "present?、js、eq?、not; 操作的结果只能交给这些组合子, 宿主语言的函数在这里用不了")
                               #'e)]))
