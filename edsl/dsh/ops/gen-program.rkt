#lang racket/base
;;; gen-program.rkt —— 生成 dsh-ops 0.5.5 改写的程序 (docs/EDSL.md 10.27、10.28): ../../racket/dsh.rkt 与
;;; ../../ocaml/dsh_plugins.ml 里标记圈出的那一段. 用法 (WSL, 本目录或任意目录):
;;;   racket gen-program.rkt           按下面的数据重新生成两段
;;;   racket gen-program.rkt --check   只核对 (check.sh 用), 不符即退出码 1
;;;
;;; 数据是从原插件量出来的结构: 原插件每次 ctx.inject 是一个部件, 回调里再 inject 的是它的子部件.
;;; 原插件换了版本或平台时, 改写的引擎在获取时核对失败, 报错里带着它记下的全部清单 (见 ../ops/engine.cjs),
;;; 照着改这里的数据, 重新生成, 再跑 check.sh. 量 Windows 结构就是这样做的.

(require racket/string racket/list racket/runtime-path "../gen-region.rkt")

(provide rkt-region ml-region) ; 便于对照生成的文本
(define-runtime-path rkt-file "../../racket/dsh.rkt")
(define-runtime-path ml-file "../../ocaml/dsh_plugins.ml")

;;; ------------------------------------------------------------------
;;; 数据

(define PLATFORMS '("linux" "win32"))
(define CHILDREN '("runtime-settings" "consumer-minimal" "consumer-standard" "consumer-ptc" "consumer-ops-ptc" "consumer-cordis"))

;; 按平台取值的字段: (by [linux 0] [win32 1]). 依赖是声明, 不能按平台变.
(struct per (alist))
(define-syntax-rule (by [pf v] ...) (per (list (cons (symbol->string 'pf) v) ...)))

;; 一个部件. owner: 原插件里登记这个 inject 的子插件 (子部件不写); deps: inject 的依赖; k: owner 以同样依赖登记的
;; 第几个; opt: 调用期 ctx.get 的服务 (可选依赖); events: 监听器 (按事件名排、同一事件里按登记次序); secs: 提示段
;; 的族名; provs: provide 的服务; typ: typert 的 "包/面"; preset: 登记 ops-ptc 预设; disp: 听元层 internal/dispatch
;; 的个数; plat: 只在这个平台上 (子部件随外层); nested: 回调里再 inject 的子部件.
(struct spec (suf owner deps k opt events secs provs typ preset disp plat nested note))
(define (P #:suf suf #:owner [owner #f] #:deps deps #:k [k 0] #:opt [opt '()] #:events [events '()] #:secs [secs '()]
           #:provs [provs '()] #:typ [typ '()] #:preset [preset #f] #:disp [disp 0] #:plat [plat #f] #:nested [nested '()]
           #:note note)
  (spec suf owner deps k opt events secs provs typ preset disp plat nested note))

(define T4 '("tools" "systemPrompt" "sandboxPolicy" "subprocess"))
(define NATIVE '("agent/created" "agent/disposed" "session/disposed" "session/event" "session/event" "system-prompt/assemble"))
(define PTC (append NATIVE '("system-prompt/change")))
(define REPL '("agent/created" "agent/disposed" "session/event"))

(define (native suf owner sec #:k [k 0] #:note note)
  (P #:suf suf #:owner owner #:deps T4 #:k k #:opt '("agents") #:events NATIVE #:secs (list sec) #:note note))
(define (ptc suf owner note)
  (P #:suf suf #:owner owner #:deps T4 #:opt '("agents" "ptcRuntime") #:events PTC #:secs '("dsh-ops:repository-tooling:mode-ptc") #:note note))
(define (replace suf owner note #:plat [plat #f] #:k [k 0])
  (P #:suf suf #:owner owner #:deps '("tools") #:k k #:opt '("agents") #:events REPL #:disp 1 #:plat plat #:note note))

;; Windows 上每个 consumer 多出的 Bash 一组 (原插件 consumer/mount.js 的 plan.shell 分支)
(define MODES '("minimal" "standard" "ptc" "ops-ptc" "cordis"))
(define (bash mode)
  (define owner (cat "consumer-" mode))
  (append
   (list
    (P #:suf (cat mode "-workspace") #:owner owner #:deps '("sandboxPolicy" "tools") #:events '("tools/execute") #:plat "win32"
       #:note (format "~a 模式执行 shell 类工具前准备工作区的 ACL (workspace-preparation.js)" mode))
    (P #:suf (cat mode "-bash") #:owner owner #:deps '("tools") #:opt '("agents" "sandboxPolicy" "sandbox" "subprocess")
       #:events '("agent/created" "agent/disposed" "session/event") #:plat "win32"
       #:note (format "~a 模式的会话 Bash (session-shells.js 的 mountSessionBash)" mode)
       #:nested (list (P #:suf "sandbox" #:deps '("sandbox") #:note "沙箱在场时重新协调")
                      (P #:suf "jobs" #:deps '("jobs") #:note "任务服务在场时记下它")
                      (P #:suf "authority" #:deps '("sandboxPolicy" "subprocess") #:note "权限与执行器在场时才发布 Bash")))
    (P #:suf (cat mode "-guidance") #:owner owner #:deps '("tools" "systemPrompt") #:events '("tools/post-execute")
       #:secs (list (cat "dsh-ops:tool-bash:" mode)) #:plat "win32"
       #:note (format "~a 模式的 Bash 提示段与任务等待的提示 (job-wait-guidance.js)" mode)))
   (if (member mode '("ptc" "ops-ptc"))
       (list (P #:suf (cat mode "-workspace-2") #:owner owner #:deps '("sandboxPolicy" "tools") #:k 1 #:events '("tools/execute")
                #:plat "win32" #:note (format "~a 模式的第二个工作区准备" mode)))
       '())))

(define PARTS
  (append
   (list
    (P #:suf "preset" #:owner "root" #:deps '("agentPresets") #:opt '("settings") #:preset #t #:note "ops-ptc 预设 (读宿主的补丁片段之后异步登记)")
    (P #:suf "settings" #:owner "runtime-settings" #:deps '("typert" "subprocess") #:provs '("opsSettings") #:typ '("dsh-ops/host")
       #:note "运行时设置的动作: 服务 opsSettings (浏览器半侧用) 与 typert 的描述")
    (native "minimal" "consumer-minimal" "dsh-ops:discovery-tools" #:note "minimal 模式的文件工具")
    (native "standard" "consumer-standard" "dsh-ops:repository-tooling:mode-standard" #:note "standard 模式的文件工具")
    (native "standard-discovery" "consumer-standard" "dsh-ops:discovery-tools" #:k 1 #:note "standard 模式的工具发现")
    ;; Linux 上是这个 consumer 的第 0 个 [tools], Windows 上第 0 个是会话 Bash
    (replace "standard-replace" "consumer-standard" "standard 模式替换官方工具" #:k (by [linux 0] [win32 1]))
    (ptc "ptc" "consumer-ptc" "ptc 模式")
    (ptc "ops-ptc" "consumer-ops-ptc" "ops-ptc 模式")
    (native "cordis" "consumer-cordis" "dsh-ops:repository-tooling:mode-cordis" #:note "cordis 模式的文件工具")
    (native "cordis-discovery" "consumer-cordis" "dsh-ops:discovery-tools" #:k 1 #:note "cordis 模式的工具发现")
    (replace "cordis-replace" "consumer-cordis" "cordis 模式替换官方工具" #:k (by [linux 0] [win32 1]))
    (replace "minimal-replace" "consumer-minimal" "minimal 模式隐藏官方的 Windows shell" #:plat "win32" #:k 1)
    (replace "ptc-replace" "consumer-ptc" "ptc 模式隐藏官方的 Windows shell" #:plat "win32" #:k 1)
    (replace "ops-ptc-replace" "consumer-ops-ptc" "ops-ptc 模式隐藏官方的 Windows shell" #:plat "win32" #:k 1))
   (append-map bash MODES)))

;; 各平台上 root 记下的 inject 次序 ("子插件:依赖")
(define T4G (group T4))
(define LINUX
  (list "root:agentPresets" "runtime-settings:typert,subprocess"
        (cat "consumer-minimal:" T4G)
        (cat "consumer-standard:" T4G) (cat "consumer-standard:" T4G) "consumer-standard:tools"
        (cat "consumer-ptc:" T4G) (cat "consumer-ops-ptc:" T4G)
        (cat "consumer-cordis:" T4G) (cat "consumer-cordis:" T4G) "consumer-cordis:tools"))
(define (win mode middle [extra-ws #f])
  (define o (cat "consumer-" mode))
  (append (list (cat o ":sandboxPolicy,tools") (cat o ":tools") (cat o ":tools,systemPrompt"))
          (if extra-ws (list (cat o ":sandboxPolicy,tools")) '())
          (for/list ([x middle]) (cat o ":" x))
          (list (cat o ":tools"))))
(define WIN32
  (append (list "root:agentPresets" "runtime-settings:typert,subprocess")
          (win "minimal" (list T4G)) (win "standard" (list T4G T4G))
          (win "ptc" (list T4G) #t) (win "ops-ptc" (list T4G) #t) (win "cordis" (list T4G T4G))))
(define ROOT (hash "linux" LINUX "win32" WIN32))

;;; ------------------------------------------------------------------
;;; 展开: 名字、外层、平台 (子部件随外层)

(struct node (s name ident parent plat nested))
(define (walk specs parent)
  (for/list ([s specs])
    (define name (if parent (cat (node-name parent) "-" (spec-suf s)) (cat "edsl-ops-" (spec-suf s))))
    (define plat (or (spec-plat s) (and parent (node-plat parent))))
    (define n (node s name (string-replace (string-replace name "edsl-ops-" "ops_") "-" "_") parent plat '()))
    (struct-copy node n [nested (walk (spec-nested s) n)])))
(define TOP (walk PARTS #f))
(define (preorder ns) (append-map (λ (n) (cons n (preorder (node-nested n)))) ns))
(define (postorder ns) (append-map (λ (n) (append (postorder (node-nested n)) (list n))) ns))
(define ALL (preorder TOP))

(define (owner n) (spec-owner (node-s n)))
(define (deps n) (spec-deps (node-s n)))
(define (opt n) (spec-opt (node-s n)))
;; 部件在平台 pf 上的字段值
(define (at v pf) (if (per? v) (cdr (assoc pf (per-alist v))) v))
(define (anyval v) (if (per? v) (append-map cdr (per-alist v)) v))
(define (plats n) (if (node-plat n) (list (node-plat n)) PLATFORMS))
(define (varies? n)
  (define s (node-s n))
  (or (ormap per? (list (spec-k s) (spec-events s) (spec-secs s) (spec-disp s)))
      (ormap (λ (c) (per? (spec-k (node-s c)))) (node-nested n))))
(define (kstr k)
  (cat "#" (if (per? k) (string-join (for/list ([kv (per-alist k)]) (format "~a:~a" (car kv) (cdr kv))) "/") (format "~a" k))))
(define (where n)
  (define s (node-s n))
  (if (node-parent n)
      (cat (where (node-parent n)) " / " (group (deps n)) (kstr (spec-k s)))
      (cat (owner n) ":" (group (deps n)) (kstr (spec-k s)))))
;; [(事件 . 同一事件上的第几个) ...]
(define (evidx events)
  (define seen (make-hash))
  (for/list ([e events])
    (define k (hash-ref seen e 0))
    (hash-set! seen e (add1 k))
    (cons e k)))

(define PAY "dsh/ops/payload.cjs")
;; 每个 agent 由哪个模式覆盖 (docs/EDSL.md 10.49): 预设是模式的预设 (原插件的 MODE_PRESET, 预设 id 与模式 id 相同);
;; 宿主没有预设登记处 (agentPresets 不在) 时, 没有预设的 agent 归 standard (原插件 presets/detect.js 的 modeOf)
(define COVER "dsh/ops/cover.cjs")

;;; ------------------------------------------------------------------
;;; Racket 版

;; 资源与登记 (平台 pf 上的值); ind 是缩进
(define (rkt-acquire n pf rec ind)
  (define s (node-s n))
  (define events (at (spec-events s) pf))
  (define secs (at (spec-secs s) pf))
  (define want
    (cat "(record [events " (qlist events) "]\n"
         ind "             [sections " (qlist secs) "] [provides " (qlist (spec-provs s)) "] [typert " (qlist (spec-typ s))
         "] [dispatch " (format "~a" (at (spec-disp s) pf)) "]\n"
         ind "             [injects " (qlist (map (λ (c) (group (deps c))) (node-nested n))) "])"))
  (define head
    (cat "(resource \"dsh/ops/part.cjs\" (field r " (if (node-parent n) "part" "engine") ") (record " rec ") "
         (q (if (node-parent n) "" (owner n))) " " (q (group (deps n))) " " (format "~a" (at (spec-k s) pf)) "\n"
         ind "     " want ")"))
  (define body
    (append
     (if (pair? (node-nested n)) '("(provide opspart (record [part h]))") '())
     (for/list ([x secs] [k (in-naturals)])
       (format "(put systemPrompt (record [name ~a] [define (js ~a \"section\" h ~a)]))" (q x) (q PAY) k))
     (for/list ([x (spec-provs s)])
       (format "(put hostServices (record [name ~a] [define (js ~a \"service\" h ~a)]))" (q x) (q PAY) (q x)))
     (for/list ([x (spec-typ s)] [k (in-naturals)])
       (define pk+face (string-split x "/"))
       (format "(put typert (record [package ~a] [face ~a] [define (js ~a \"typert\" h ~a)]))"
               (q (car pk+face)) (q (cadr pk+face)) (q PAY) k))
     (if (spec-preset s) (list (format "(put agentPresets (record [id \"ops-ptc\"] [define (js ~a \"preset\" h)]))" (q PAY))) '())
     (for/list ([ek (evidx events)])
       (format "(put events (record [event ~a] [handler (js ~a \"listener\" h ~a ~a)]))" (q (car ek)) (q PAY) (q (car ek)) (cdr ek)))
     (for/list ([c (node-nested n)]) (format "(spawn ~a)" (node-name c)))))
  (cons (if (pair? body) (cat ind "(h <- " (substring head 1)) (cat ind head))
        (for/list ([b body]) (cat ind b))))

(define (rkt-part n)
  (define s (node-s n))
  (define key (if (node-parent n) "opspart" "opsctx"))
  (define vars
    (append (for/list ([k (deps n)] [i (in-naturals)]) (cons k (format "s~a" i)))
            (for/list ([k (opt n)] [i (in-naturals)]) (cons k (format "o~a" i)))))
  (define rec (string-join (for/list ([kv vars]) (format "[~a ~a]" (car kv) (cdr kv))) " "))
  (define lines
    (append
     (list (format ";; 部件: ~a -- ~a." (where n) (spec-note s)) (format "(define-plugin ~a" (node-name n)) "  #:host dsh")
     (if (node-plat n) (list (format "  #:platform (~a)" (node-plat n))) '())
     (list (format "  #:local (~a)" key)
           (format "  #:inject (~a)" (string-join (append (deps n) (if (pair? (spec-provs s)) '("hostServices") '())
                                                          (if (pair? (anyval (spec-events s))) '("events") '()))
                                                  " ")))
     (if (pair? (opt n)) (list (format "  #:optional (~a)" (string-join (opt n) " "))) '())
     (if (pair? (node-nested n)) '("  #:provide (opspart)") '())
     (list (format "  (r <- read ~a)" key))
     (for/list ([k (deps n)] [i (in-naturals)]) (format "  (s~a <- read ~a)" i k))
     (for/list ([k (opt n)] [i (in-naturals)]) (format "  (o~a <- read? ~a)" i k))
     (if (varies? n)
         (list "  (platform-case"
               (cat (string-join (for/list ([pf (plats n)])
                                   (cat "   [(" pf ")\n" (string-join (rkt-acquire n pf rec "    ") "\n") "]"))
                                 "\n")
                    ")"))
         (rkt-acquire n (car (plats n)) rec "  "))))
  (cat (string-join (append (drop-right lines 1) (list (cat (last lines) ")"))) "\n") "\n"))

(define (rkt-root-branch pf)
  (define spawned (filter (λ (n) (member (node-plat n) (list #f pf))) TOP))
  (cat "   [(" pf ")\n"
       "    (e <- resource \"dsh/ops/root.cjs\" (record [tools t] [agentPresets a] [sessionProjections j])\n"
       "         (record [children " (qlist CHILDREN) "]\n"
       "                 [injects (list" (apply cat (for/list ([x (hash-ref ROOT pf)]) (cat "\n                                " (q x)))) ")]))\n"
       "    (provide opsctx (record [engine e]))\n"
       "    (put events (record [event \"tools/change\"] [handler (js " (q PAY) " \"toolChange\" e)] [prepend #t]))\n"
       (string-join (for/list ([n spawned]) (format "    (spawn ~a)" (node-name n))) "\n") "\n"
       "    (each agent (g)\n"
       "      (v <- entry)\n"
       "      (for-literal ([m ops-modes]) (cover-when v e g m))\n"
       "      (when (not (present? a)) (when (not (present? (field v preset))) (cover e g \"standard\"))))]"))

;; 按模式获取 cover 的语句 (生成时的抽象, docs/EDSL.md 10.50): 模式表是字面量表, 获取写成模板
(define (rkt-cover-defs)
  (cat ";; 模式表与按模式获取 cover 的模板 (生成时的抽象, docs/EDSL.md 10.50), 外层的 each agent 用.\n"
       "(define-literal ops-modes (" (string-join (map q MODES) " ") "))\n"
       "(define-template (cover e g mode) (resource " (q COVER) " e mode g))\n"
       "(define-template (cover-when v e g mode) (when (eq? (field v preset) mode) (cover e g mode)))\n"))

(define RKT-HEAD #<<END
;; dsh-ops 0.5.5 宿主半侧的改写 (docs/EDSL.md 10.27, 10.28). 业务逻辑原样取自发布包, 见 ../dsh/ops/engine.cjs.
;; 原插件的 apply 与它挂的六个子插件 (runtime-settings、五个 consumer) 的 apply 只跑一次 (共享模块状态与模式表),
;; 外层获取它们 (root 资源), 经私有键 opsctx 把句柄交给子 fiber; 原插件的每次 ctx.inject 对应一个部件 (依赖相同),
;; 各自调用对应的那个回调 (part 资源) 再逐项登记: 提示段、监听器、服务、typert、预设. 回调里再 inject 的
;; (Windows 上的会话 Bash) 是部件的子部件, 经私有键 opspart 拿到外层部件. 图按平台生成: Windows 上 consumer 多出
;; Bash 一组 (#:platform (win32) 的部件), root 记下的 inject 次序也不同 (platform-case).
;; 每个 agent 由哪个模式覆盖写在外层的 each agent 里 (docs/EDSL.md 10.49): 成员读 agent 的条目 { preset }, 按模式获取
;; cover, 原插件的门照这张覆盖表判断. 怎么挂工具 (agent.ctx.plugin 建的子 fiber) 仍是载荷, 由 part 的释放兜住.
END
  )
(define RKT-ROOT #<<END
;; 外层: 原插件的 apply (root 资源; tools 只用来取真实的 Cordis 根, 见 engine.cjs), 句柄经私有键 opsctx 交给子 fiber;
;; 元层的 internal/dispatch 换成这里一个公开的 tools/change 监听器 (prepend), 交给各部件记下的回调.
;; 每个 agent 一个成员, 预设是哪个模式的就获取那个模式的 cover; 没有预设登记处时, 没有预设的 agent 归 standard.
;; 会话换了预设, 条目变了, 成员按新预设重新加载: 旧模式的 cover 释放 (那个模式撤下工具), 新模式的获取.
(define-plugin edsl-ops
  #:host dsh
  #:inject (tools events)
  #:optional (agentPresets sessionProjections)
  #:provide (opsctx)
  (t <- read tools)
  (a <- read? agentPresets)
  (j <- read? sessionProjections)
  (platform-case
END
  )

(define (rkt-region)
  (cat RKT-HEAD "\n\n"
       (string-join (map rkt-part ALL) "\n") "\n"
       (rkt-cover-defs) "\n"
       RKT-ROOT "\n"
       (string-join (map rkt-root-branch PLATFORMS) "\n") "))\n"))

;;; ------------------------------------------------------------------
;;; OCaml 版

(define OPORT (hash "typert" "typert_view" "tools" "tools_view" "systemPrompt" "systemPrompt_view"
                    "agentPresets" "agentPresets_view" "connection" "connection_view" "settings" "settings_view"))
(define (op k) (hash-ref OPORT k k))
(define (olist ks)
  (if (null? ks) "[]" (cat "[ " (string-join (for/list ([k ks]) (format "(~a, ~a)" (q k) (op k))) "; ") " ]")))
(define (sl xs) (cat "[" (string-join (map q xs) "; ") "]"))
;; 按平台取值的字段: (pf [ ("linux", 值); ... ])
(define (per-ml v r)
  (if (per? v)
      (cat "(pf [ " (string-join (for/list ([kv (per-alist v)]) (format "(~a, ~a)" (q (car kv)) (r (cdr kv)))) "; ") " ])")
      (r v)))
(define (num x) (format "~a" x))

(define (ml-part n)
  (define s (node-s n))
  (define nested
    (if (pair? (node-nested n))
        (cat "[ " (string-join (for/list ([c (node-nested n)]) (format "(~a, ~a)" (node-ident c) (q (group (deps c))))) "; ") " ]")
        "[]"))
  (cat (format "  (* 部件: ~a -- ~a *)\n" (where n) (spec-note s))
       (format "  let ~a =\n" (node-ident n))
       (format "    ops_part ~~name:~a ~~owner:~a ~~k:~a ~~listens:~a ~~ports:~a ~~opt:~a\n"
               (q (node-name n)) (q (if (node-parent n) "" (owner n))) (per-ml (spec-k s) num)
               (if (pair? (anyval (spec-events s))) "true" "false") (olist (deps n)) (olist (opt n)))
       (format "      ~~events:~a ~~sections:~a ~~provides:~a ~~typert:~a ~~preset:~a ~~dispatch:~a\n"
               (per-ml (spec-events s) sl) (per-ml (spec-secs s) sl) (sl (spec-provs s)) (sl (spec-typ s))
               (if (spec-preset s) "true" "false") (per-ml (spec-disp s) num))
       (format "      ~~nested:~a\n" nested)))

(define (ml-cover m) (format "resource ~a [ e; str ~a; g ] (fun _ -> done_)" (q COVER) (q m)))
;; 外层的 each agent (同 Racket 版的 when 序列: seq 套 if_, 最后一个 when 没有后续)
(define ML-EACH
  (cat "(each_scoped agent (fun g here -> entry here (fun v ->\n"
       (apply cat (for/list ([m MODES])
                    (format "                     seq (if_ (eq (field v \"preset\") (str ~a)) (~a) done_) (\n" (q m) (ml-cover m))))
       "                     if_ (not_ (present a)) (if_ (not_ (present (field v \"preset\"))) (" (ml-cover "standard") ") done_) done_"
       (make-string (length MODES) #\)) ")) done_)"))
(define (ml-branch pf)
  (define spawned (filter (λ (n) (member (node-plat n) (list #f pf))) TOP))
  (define spawns (for/fold ([acc ML-EACH]) ([n (reverse spawned)]) (format "(spawn ~a ~a)" (node-ident n) acc)))
  (cat "      | " (q pf) " ->\n"
       "          resource \"dsh/ops/root.cjs\"\n"
       "            [ record [ (\"tools\", t); (\"agentPresets\", a); (\"sessionProjections\", j) ];\n"
       "              record\n"
       "                [ (\"children\", list (List.map str [" (string-join (map q CHILDREN) "; ") "]));\n"
       "                  (\"injects\", list (List.map str [ "
       (string-join (map q (hash-ref ROOT pf)) ";\n                                                  ") " ])) ] ]\n"
       "            (fun e ->\n"
       "              provide opsctx (record [ (\"engine\", e) ])\n"
       "                (put_port events_port (D.prepended ~event:(str \"tools/change\") ~handler:(js op [ str \"toolChange\"; e ]))\n"
       "                   " spawns "))"))

;; plugins 的次序与 Racket 版相同 (定义的先序, 按平台过滤), 外层最后
(define (ml-plugins)
  (define segs
    (for/fold ([acc '()] #:result (reverse acc)) ([n ALL])
      (if (and (pair? acc) (equal? (car (car acc)) (node-plat n)))
          (cons (cons (car (car acc)) (append (cdr (car acc)) (list (node-ident n)))) (cdr acc))
          (cons (cons (node-plat n) (list (node-ident n))) acc))))
  (string-join
   (append (for/list ([sg segs])
             (define l (cat "[ " (string-join (cdr sg) "; ") " ]"))
             (if (car sg) (format "(if Sym.on_platform [ ~a ] then ~a else [])" (q (car sg)) l) l))
           '("[ ops_plugin ]"))
   " @ "))

(define ML-HEAD #<<END
  (* dsh-ops 0.5.5 宿主半侧的改写 (同 ../racket/dsh.rkt). 原插件每个 inject 回调对应一个部件 (part 资源),
     回调里再 inject 的是部件的子部件 (经 opspart 拿到外层部件); 图按平台生成 (Sym.platform) *)
  let op = "dsh/ops/payload.cjs"
  let events_port = events
  (* 部件里按平台取值的字段 (Racket 版写成 platform-case) *)
  let pf l = List.assoc !Sym.platform l

  (* 同一事件上的第几个: [a; b; a] -> [(a, 0); (b, 0); (a, 1)] *)
  let ev_index events =
    let rec go seen = function
      | [] -> []
      | e :: rest ->
          let k = try List.assoc e seen with Not_found -> 0 in
          (e, k) :: go ((e, k + 1) :: List.remove_assoc e seen) rest
    in
    go [] events

  (* 部件: owner 的第 k 个以依赖 ports 登记的回调 (owner 为 "" 时是外层部件里的嵌套回调, 经 opspart 拿到外层部件);
     登记 sections、provides、typert、preset、events; nested 非空时私有地提供 opspart 并 spawn 子部件 *)
  let ops_part ~name ~owner ~k ~listens ~ports ~opt ~events ~sections ~provides ~typert:typ ~preset ~dispatch ~nested =
    let decl l = List.map (fun (_, p) -> Port.decl p) l in
    let ports_decl =
      decl ports @ (if provides = [] then [] else [ Port.decl hostServices ]) @ if listens then [ Port.decl events_port ] else []
    in
    let parent, handle = if owner = "" then (opspart, "part") else (opsctx, "engine") in
    plugin ~name ~inject:[] ~ports:ports_decl ~local:[ parent ] ~optional:[] ~optional_ports:(decl opt)
      ~provide:(if nested = [] then [] else [ opspart ])
      (read parent (fun r ->
           reads ports
             (fun vs ->
               reads_opt opt
                 (fun os ->
                   let strs l = list (List.map str l) in
                   let want =
                     record
                       [ ("events", strs events); ("sections", strs sections); ("provides", strs provides);
                         ("typert", strs typ); ("dispatch", int dispatch);
                         ("injects", strs (List.map (fun (_, g) -> g) nested)) ]
                   in
                   let args = [ field r handle; record (vs @ os); str owner; str (String.concat "," (List.map fst ports)); int k; want ] in
                   let puts h =
                     (if nested = [] then fun rest -> rest else fun rest -> provide opspart (record [ ("part", h) ]) rest)
                     (List.fold_right
                       (fun (k, n) rest -> put_port systemPrompt (D.section ~name:(str n) ~define:(js op [ str "section"; h; int k ])) rest)
                       (List.mapi (fun k n -> (k, n)) sections)
                       (List.fold_right
                          (fun n rest -> put_port hostServices (D.host_service ~name:(str n) ~define:(js op [ str "service"; h; str n ])) rest)
                          provides
                          (List.fold_right
                             (fun (k, x) rest ->
                               match String.split_on_char '/' x with
                               | [ pk; face ] ->
                                   put_port typert
                                     (D.typert_contribution ~package:(str pk) ~face:(str face) ~define:(js op [ str "typert"; h; int k ]))
                                     rest
                               | _ -> invalid_arg x)
                             (List.mapi (fun k x -> (k, x)) typ)
                             ((if preset then fun rest -> put_port agentPresets (D.preset ~id:(str "ops-ptc") ~define:(js op [ str "preset"; h ])) rest
                               else fun rest -> rest)
                                (List.fold_right
                                   (fun (e, k) rest ->
                                     put_port events_port (D.listener ~event:(str e) ~handler:(js op [ str "listener"; h; str e; int k ])) rest)
                                   (ev_index events)
                                   (List.fold_right (fun (c, _) rest -> spawn c rest) nested done_))))))
                   in
                   if sections = [] && provides = [] && typ = [] && (not preset) && events = [] && nested = [] then
                     resource "dsh/ops/part.cjs" args (fun _ -> done_)
                   else resource "dsh/ops/part.cjs" args puts)
                 [])
             []))
END
  )
(define ML-ROOT #<<END
  (* 外层: 原插件的 apply (root 资源; tools 只用来取真实的 Cordis 根), 元层 internal/dispatch 换成公开的 tools/change.
     root 记下的 inject 次序随平台变 *)
  let ops_plugin =
    plugin ~name:"edsl-ops" ~inject:[] ~ports:[ Port.decl tools; Port.decl events_port ] ~optional:[]
      ~optional_ports:[ Port.decl agentPresets; Port.decl sessionProjections ] ~provide:[ opsctx ]
      (read_port tools_view (fun t ->
           read_port_opt agentPresets_view (fun a ->
           read_port_opt sessionProjections_view (fun j ->
           match !Sym.platform with
END
  )
(define ML-TAIL #<<END
      | pf -> failwith ("edsl-ops: no graph for platform " ^ pf))))
        : (_, _, [ `Opsctx ]) prog)
END
  )

(define (ml-region)
  (cat ML-HEAD "\n\n"
       (string-join (map ml-part (postorder TOP)) "\n") "\n"
       ML-ROOT "\n"
       (string-join (map ml-branch PLATFORMS) "\n") "\n"
       ML-TAIL "\n"
       "\n  let ops_plugins =\n    " (ml-plugins) "\n"))

;;; ------------------------------------------------------------------

(module+ main
  (define check? (check-mode?))
  (define ok1 (splice! rkt-file
                       ";; >>> 以下由 ../dsh/ops/gen-program.rkt 生成; 改那里的数据再运行它, 不要手改"
                       ";; <<< 以上由 ../dsh/ops/gen-program.rkt 生成"
                       (rkt-region) check?))
  (define ok2 (splice! ml-file
                       "  (* >>> 以下由 ../dsh/ops/gen-program.rkt 生成; 改那里的数据再运行它, 不要手改 *)"
                       "  (* <<< 以上由 ../dsh/ops/gen-program.rkt 生成 *)"
                       (ml-region) check?))
  (unless (and ok1 ok2) (exit 1)))
