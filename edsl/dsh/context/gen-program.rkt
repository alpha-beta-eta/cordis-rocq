#lang racket/base
;;; gen-program.rkt —— 生成 dsh-context 0.87.1 改写的程序 (docs/EDSL.md 10.26): ../../racket/dsh.rkt 与
;;; ../../ocaml/dsh_plugins.ml 里标记圈出的那一段. 用法 (WSL):
;;;   racket gen-program.rkt           按下面的数据重新生成两段
;;;   racket gen-program.rkt --check   只核对 (check.sh 用), 不符即退出码 1
;;;
;;; 数据是从原插件量出来的结构: 原插件的 18 次 ctx.inject 各是一个子 fiber; 外层登记三个投影与六个监听器.
;;; 原插件换了版本时, 改写的引擎在获取时核对失败 (见 ../context/engine.cjs), 照着改这里的数据再重新生成.

(require racket/string racket/list racket/runtime-path "../gen-region.rkt")
(provide rkt-region ml-region) ; 便于对照生成的文本

(define-runtime-path rkt-file "../../racket/dsh.rkt")
(define-runtime-path ml-file "../../ocaml/dsh_plugins.ml")

;;; ------------------------------------------------------------------
;;; 数据

(define ALL5 '("connection" "sessionQuery" "sessions" "sessionProjectionCache" "sessionProjections"))
;; 一个子 fiber: (名字后缀 依赖 可选依赖 路由的末段 提示段 注释); 次序就是原插件 inject 的次序
(define T
  `(("version" ("connection") () ("version") () "版本")
    ("balance" ("connection") () ("balance") () "余额 (调用期从外层读账户与设置)")
    ("recom" ("connection") () ("recom") () "推荐")
    ("skills" ("connection") () ("skills") () "技能目录")
    ("fleet" ("connection") ("sessions" "sessionPersistence") ("fleet") () "子 agent 一览 (装上时就读会话与持久化)")
    ("attachment" ("connection") () ("attachment") () "附件预览")
    ("detail" ("connection" "sessions") () ("detail") () "上下文明细")
    ("delta" ("connection" "sessions") () ("delta") () "明细增量")
    ("facts" ("connection") ("sessions" "sessionProjections") ("facts") () "会话事实 (调用期读会话与投影)")
    ("history" ("connection") ("sessions" "sessionQuery") ("history") () "历史 (装上时就读会话与查询)")
    ("commands" ("connection" "sessionQuery") ("sessionPersistence") ("commands") () "命令页 (调用期读持久化)")
    ("heads" ,ALL5 ("sessionPersistence") ("heads") () "各会话的头部 (装上时就读持久化)")
    ("sweep" ("sessionProjectionCache" "storageDomain") () () ()
     "持久化的 contextTimeline 行压缩成只有头部的形状 (后台遍历, 原插件不能中止, 这里也不能)")
    ("backfill" ("connection") () ("backfill") () "回填的状态与触发")
    ("backfill-runner" ("sessionQuery" "sessionProjectionCache" "sessionPersistence" "sessions") () () ()
     "投影回填的执行者 (释放即 abort)")
    ("snapshot" ,ALL5 () ("snapshot") () "快照")
    ("overview" ,ALL5 () ("overview") () "概览")
    ("prompt" ("systemPrompt") () () ("dsh-context:prompt-prefix" "dsh-context:prompt-suffix")
     "系统提示前后两段 (次序由宿主的 getSectionOrder 给出, 在载荷里算)")))
(define API "/api/dsh-context/")
;; 外层的可选依赖: 原插件的 apply 与回调在调用期从根上读的服务 (审计 S1)
(define OPT-ROOT '("appReady" "deepseekAccount" "credentials" "settings" "llm" "agents" "agentPresets" "skills"
                   "workspaceRegistry" "attachments" "dshHomePath" "sessionQuery" "sessionPersistence"))
;; 外层的监听器: (事件 同一事件上的第几个 prepend?), 次序同原插件登记的次序
(define EVENTS '(("agent/pre-step" 0 #t) ("session/event" 0 #f) ("session/disposed" 0 #f)
                 ("session/disposed" 1 #f) ("session/created" 0 #f) ("session/disposed" 2 #f)))
;; 投影: (键 stateVersion)
(define PROJ '(("contextTimeline" 47) ("contextHeaders" 1) ("contextActivity" 7)))

(define (t-suf t) (list-ref t 0))
(define (t-deps t) (list-ref t 1))
(define (t-opt t) (list-ref t 2))
(define (t-routes t) (list-ref t 3))
(define (t-secs t) (list-ref t 4))
(define (t-note t) (list-ref t 5))
(define PAY "dsh/context/payload.cjs")

;;; ------------------------------------------------------------------
;;; Racket 版

(define (rkt-child i t)
  (define deps (t-deps t))
  (define opt (t-opt t))
  (define rec
    (string-join (append (for/list ([k deps] [n (in-naturals)]) (format "[~a s~a]" k n))
                         (for/list ([k opt] [n (in-naturals)]) (format "[~a o~a]" k n)))
                 " "))
  (define rl (qlist (map (λ (r) (cat API r)) (t-routes t))))
  (define sl (qlist (t-secs t)))
  (define puts
    (append
     (for/list ([r (t-routes t)])
       (cat "  (put connection (record [path " (q (cat API r)) "] [methods (list \"POST\")] [requestBody \"buffered\"]\n"
            "                           [fetch (js " (q PAY) " \"route\" h " (q (cat API r)) ")]))"))
     (for/list ([x (t-secs t)])
       (format "  (put systemPrompt (record [name ~a] [define (js ~a \"section\" h ~a)]))" (q x) (q PAY) (q x)))))
  (define lines
    (append
     (list (format ";; 子 fiber: 原插件第 ~a 个 inject 回调 -- ~a." i (t-note t))
           (format "(define-plugin edsl-context-~a" (t-suf t)) "  #:host dsh" "  #:local (dshctx)"
           (format "  #:inject (~a)" (string-join deps " ")))
     (if (pair? opt) (list (format "  #:optional (~a)" (string-join opt " "))) '())
     (list "  (r <- read dshctx)")
     (for/list ([k deps] [n (in-naturals)]) (format "  (s~a <- read ~a)" n k))
     (for/list ([k opt] [n (in-naturals)]) (format "  (o~a <- read? ~a)" n k))
     (if (pair? puts)
         (cons (format "  (h <- resource \"dsh/context/part.cjs\" (field r engine) (record ~a) ~a ~a\n       ~a ~a)" rec i (q (group deps)) rl sl)
               puts)
         (list (format "  (resource \"dsh/context/part.cjs\" (field r engine) (record ~a) ~a ~a ~a ~a)" rec i (q (group deps)) rl sl)))))
  (cat (string-join (append (drop-right lines 1) (list (cat (last lines) ")"))) "\n") "\n"))

(define RKT-HEAD #<<END
;; dsh-context 0.87.1 宿主半侧的改写 (docs/EDSL.md 10.26). 业务逻辑原样取自发布包, 见 ../dsh/context/engine.cjs.
;; 原插件的 apply 只能跑一次 (十几个回调共享它建的状态), 所以外层获取它 (root 资源), 经私有键 dshctx 把句柄交给
;; 子 fiber; 原插件的 18 次 ctx.inject 各对应一个子 fiber (依赖相同), 各自调用对应的那个回调 (part 资源) 再逐项登记.
;; 原插件每个回调一个 fiber, 撞名只坏那一条路由; 这里同样. 原插件在调用期 ctx.get 的服务 (审计 S1) 在这里是可选依赖,
;; 写在实际读它的那一层.
END
  )

(define (rkt-root)
  (define var (for/list ([k OPT-ROOT] [n (in-naturals)]) (cons k (format "a~a" n))))
  (cat
   ";; 外层: 原插件的 apply (root 资源), 句柄经私有键 dshctx 交给子 fiber; 三个投影 (定义与 stateVersion 由端口核对,\n"
   ";; 宿主交回的句柄经 onHandle 兑现原插件 register 的 promise); 六个监听器 (agent/pre-step 是 waterfall, 排在最前,\n"
   ";; 原插件用它给消息补 id); 工具归因 (替换 tools.register、监听 internal/get) 不运行, 见 engine.cjs 的文件头.\n"
   "(define-plugin edsl-context\n"
   "  #:host dsh\n"
   "  #:inject (sessionProjections events)\n"
   "  #:optional (" (string-join OPT-ROOT " ") ")\n"
   "  #:provide (dshctx)\n"
   "  (j <- read sessionProjections)\n"
   (apply cat (for/list ([kv var]) (format "  (~a <- read? ~a)\n" (cdr kv) (car kv))))
   "  (e <- resource \"dsh/context/root.cjs\"\n"
   "       (record [sessionProjections j] " (string-join (for/list ([kv var]) (format "[~a ~a]" (car kv) (cdr kv))) " ") ")\n"
   "       (record [events " (qlist (for/list ([e EVENTS]) (if (caddr e) (cat (car e) " prepend") (car e)))) "]\n"
   "               [projections " (qlist (map car PROJ)) "]\n"
   "               [injects (list" (apply cat (for/list ([t T]) (cat "\n                              " (q (group (t-deps t)))))) ")]))\n"
   "  (provide dshctx (record [engine e]))\n"
   (apply cat
          (for/list ([p PROJ])
            (format (cat "  (put sessionProjections (record [key ~a] [stateVersion ~a]\n"
                         "                                  [define (js ~a \"projection\" e ~a)]\n"
                         "                                  [onHandle (js ~a \"handle\" e ~a)]))\n")
                    (q (car p)) (cadr p) (q PAY) (q (car p)) (q PAY) (q (car p)))))
   (apply cat
          (for/list ([e EVENTS])
            (format "  (put events (record [event ~a] [handler (js ~a \"listener\" e ~a ~a)]~a))\n"
                    (q (car e)) (q PAY) (q (car e)) (cadr e) (if (caddr e) " [prepend #t]" ""))))
   (string-join (for/list ([t T]) (format "  (spawn edsl-context-~a)" (t-suf t))) "\n") ")\n"))

(define (rkt-region)
  (cat RKT-HEAD "\n\n"
       (string-join (for/list ([t T] [i (in-naturals)]) (rkt-child i t)) "\n") "\n"
       (rkt-root)))

;;; ------------------------------------------------------------------
;;; OCaml 版

(define OPORT (hash "connection" "connection_view" "sessionProjections" "sessionProjections_view"
                    "systemPrompt" "systemPrompt_view" "agentPresets" "agentPresets_view" "skills" "skills_view" "settings" "settings_view"))
(define (op k) (hash-ref OPORT k k))
(define (olist ks)
  (if (null? ks) "[]" (cat "[ " (string-join (for/list ([k ks]) (format "(~a, ~a)" (q k) (op k))) "; ") " ]")))
(define (sl xs) (cat "[" (string-join (map q xs) "; ") "]"))
(define (ident t) (cat "context_" (string-replace (t-suf t) "-" "_")))
;; 按宽度填行 (同 ocamlformat 的折行): 缩进 indent 之后, 连同行尾的 ";" 不超过 width 列, 项之间 "; "
(define (fill xs indent width)
  (let loop ([xs xs] [line '()] [acc '()])
    (define (flush) (cons (string-join (reverse line) "; ") acc))
    (cond
      [(null? xs) (reverse (if (null? line) acc (flush)))]
      [(and (pair? line)
            (> (+ indent (string-length (string-join (reverse (cons (car xs) line)) "; ")) 1) width))
       (loop xs '() (flush))]
      [else (loop (cdr xs) (cons (car xs) line) acc)])))
;; 每 n 个一行
(define (rows xs n sep)
  (let loop ([xs xs] [acc '()])
    (if (null? xs) (reverse acc)
        (loop (if (> (length xs) n) (drop xs n) '()) (cons (string-join (take xs (min n (length xs))) sep) acc)))))

(define (ml-child i t)
  (cat (format "  (* 第 ~a 个 inject 回调: ~a *)\n" i (t-note t))
       (format "  let ~a =\n" (ident t))
       (format "    context_child ~~name:\"edsl-context-~a\" ~~index:~a ~~ports:~a\n" (t-suf t) i (olist (t-deps t)))
       (format "      ~~opt:~a ~~routes:~a ~~sections:~a\n" (olist (t-opt t)) (sl (t-routes t)) (sl (t-secs t)))))

(define ML-HEAD #<<END
  (* dsh-context 0.87.1 宿主半侧的改写 (同 ../racket/dsh.rkt). 原插件每个 inject 回调对应一个子 fiber (part 资源) *)
  let cp = "dsh/context/payload.cjs"
  let ctx_api = "/api/dsh-context/"

  (* 子 fiber: 第 index 个回调, 依赖 ports 与 opt; 登记 routes (路径的末段) 与 sections *)
  let context_child ~name ~index ~ports ~opt ~routes ~sections =
    let decl l = List.map (fun (_, p) -> Port.decl p) l in
    let routes = List.map (( ^ ) ctx_api) routes in
    plugin ~name ~inject:[] ~ports:(decl ports) ~local:[ dshctx ] ~optional:[] ~optional_ports:(decl opt) ~provide:[]
      (read dshctx (fun r ->
           reads ports
             (fun vs ->
               reads_opt opt
                 (fun os ->
                   let args =
                     [ field r "engine"; record (vs @ os); int index; str (String.concat "," (List.map fst ports));
                       list (List.map str routes); list (List.map str sections) ]
                   in
                   if routes = [] && sections = [] then resource "dsh/context/part.cjs" args (fun _ -> done_)
                   else
                     resource "dsh/context/part.cjs" args (fun h ->
                         List.fold_right
                           (fun p k ->
                             put_port connection
                               (D.fetch_route ~path:(str p) ~methods:(list [ str "POST" ]) ~request_body:(str "buffered")
                                  ~fetch:(js cp [ str "route"; h; str p ]) ())
                               k)
                           routes
                           (List.fold_right
                              (fun n k -> put_port systemPrompt (D.section ~name:(str n) ~define:(js cp [ str "section"; h; str n ])) k)
                              sections done_)))
                 [])
             []))
END
  )

(define (ml-root)
  (define spawns (for/fold ([acc "done_"]) ([t (reverse T)]) (format "(spawn ~a ~a)" (ident t) acc)))
  (cat
   "  let context_listeners =\n"
   "    [ " (string-join (rows (for/list ([e EVENTS]) (format "(~a, ~a, ~a)" (q (car e)) (cadr e) (if (caddr e) "true" "false"))) 3 "; ")
                        ";\n      ") " ]\n\n"
   "  let context_projections = [ " (string-join (for/list ([p PROJ]) (format "(~a, ~a)" (q (car p)) (cadr p))) "; ") " ]\n\n"
   "  let context_injects =\n"
   "    [ " (string-join (for/list ([t T]) (q (group (t-deps t)))) ";\n      ") " ]\n\n"
   "  (* 外层: 原插件的 apply (root 资源), 三个投影, 六个监听器, 十八个子 fiber; 工具归因不运行 *)\n"
   "  let context_plugin =\n"
   "    let opt =\n"
   "      [ " (string-join (fill (for/list ([k OPT-ROOT]) (format "(~a, ~a)" (q k) (op k))) 8 124)";\n        ") " ]\n"
   "    in\n"
   "    plugin ~name:\"edsl-context\" ~inject:[] ~ports:[ Port.decl sessionProjections; Port.decl events ] ~optional:[]\n"
   "      ~optional_ports:(List.map (fun (_, p) -> Port.decl p) opt) ~provide:[ dshctx ]\n"
   "      (read_port sessionProjections_view (fun j ->\n"
   "           reads_opt opt\n"
   "             (fun os ->\n"
   "               resource \"dsh/context/root.cjs\"\n"
   "                 [ record ((\"sessionProjections\", j) :: os);\n"
   "                   record\n"
   "                     [ (\"events\", list (List.map (fun (e, _, p) -> str (if p then e ^ \" prepend\" else e)) context_listeners));\n"
   "                       (\"projections\", list (List.map (fun (k, _) -> str k) context_projections));\n"
   "                       (\"injects\", list (List.map str context_injects)) ] ]\n"
   "                 (fun e ->\n"
   "                   provide dshctx (record [ (\"engine\", e) ])\n"
   "                     (List.fold_right\n"
   "                        (fun (k, v) rest ->\n"
   "                          put_port sessionProjections\n"
   "                            (D.projection ~key:(str k) ~state_version:v ~define:(js cp [ str \"projection\"; e; str k ])\n"
   "                               ~on_handle:(js cp [ str \"handle\"; e; str k ]) ())\n"
   "                            rest)\n"
   "                        context_projections\n"
   "                        (List.fold_right\n"
   "                           (fun (ev, i, p) rest ->\n"
   "                             let handler = js cp [ str \"listener\"; e; str ev; int i ] in\n"
   "                             put_port events\n"
   "                               (if p then D.prepended ~event:(str ev) ~handler else D.listener ~event:(str ev) ~handler)\n"
   "                               rest)\n"
   "                           context_listeners\n"
   "                           " spawns "))))\n"
   "             [])\n"
   "        : (_, _, [ `Dshctx ]) prog)\n"))

(define (ml-region)
  (cat ML-HEAD "\n\n"
       (string-join (for/list ([t T] [i (in-naturals)]) (ml-child i t)) "\n") "\n"
       (ml-root) "\n"
       "  let context_plugins =\n"
       "    [ " (string-join (append (map ident T) '("context_plugin")) "; ") " ]\n"))

;;; ------------------------------------------------------------------

(module+ main
  (define check? (check-mode?))
  (define ok1 (splice! rkt-file
                       ";; >>> 以下由 ../dsh/context/gen-program.rkt 生成; 改那里的数据再运行它, 不要手改"
                       ";; <<< 以上由 ../dsh/context/gen-program.rkt 生成"
                       (rkt-region) check?))
  (define ok2 (splice! ml-file
                       "  (* >>> 以下由 ../dsh/context/gen-program.rkt 生成; 改那里的数据再运行它, 不要手改 *)"
                       "  (* <<< 以上由 ../dsh/context/gen-program.rkt 生成 *)"
                       (ml-region) check?))
  (unless (and ok1 ok2) (exit 1)))
