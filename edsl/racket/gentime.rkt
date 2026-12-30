#lang racket/base
;;; gentime.rkt —— 生成时的抽象 (edsl/PROTOTYPE.md 10.50, edsl/PRINCIPLES.md P7): 语句模板、插件模板、字面量表,
;;; for-literal 与 case-literal 的顶层形式, literal-append 与 literal-join 的折叠. 都在展开期做完, 输出里没有它们;
;;; 展开出的形式交给 lang.rkt 照常检查与解释. lang.rkt 导入这里的宏并原样导出, 语句位置上的模板调用、for-literal、
;;; case-literal 由 lang.rkt 的 stmts 用这里导出的展开期函数分派.
;;;
;;; 插件模板展开成 (define-plugin 名字 ...): define-plugin 取调用处的词法上下文 (插件模块的语言是 lang.rkt, 那里
;;; 它绑定到 lang.rkt 的 define-plugin; 插件模块写不出 define, 所以不会被遮住).

(require (for-syntax (rename-in racket/base [raise-syntax-error raise-syntax-error0]) racket/list racket/string syntax/parse))

(provide define-template define-plugin-template define-literal top-for-literal top-case-literal
         (for-syntax raise-syntax-error stack-note reserved check-name! literal? template-ref expand-template
                     ptmpl? fold-literals plugin-name-of literal-values subst))

;; 展开期报错都附上语法节点带的模板展开栈 (stack-note, 见下面); lang.rkt 也用这一个
(begin-for-syntax
  (define (raise-syntax-error who msg [stx #f] [sub #f])
    (if sub
        (raise-syntax-error0 who (string-append msg (stack-note stx)) stx sub)
        (raise-syntax-error0 who (string-append msg (stack-note stx)) stx))))

(begin-for-syntax
  ;; 模板: pos 是定义的位置 (只能调用位置在前的模板), params 与 body 是定义处的语法 (quote-syntax)
  ;; 写在别处 (模块顶层、表达式里) 即报错
  (struct tmpl (name pos line params body)
    #:property prop:procedure
    (λ (self stx) (raise-syntax-error (tmpl-name self) "语句模板只能写在插件体里语句的位置" stx)))
  ;; 插件模板: 当宏用, 顶层的调用展开成 define-plugin
  (struct ptmpl (name pos line params frags body)
    #:property prop:procedure
    (λ (self stx) (expand-plugin-template self stx)))
  ;; 字面量表
  (struct litt (vals)
    #:property prop:procedure
    (λ (self stx) (raise-syntax-error 'define-literal "字面量表只能写在 for-literal 里" stx)))
  ;; 语言自己的形式, 不能用作模板或字面量表的名字
  (define reserved '(read read? ext observe entry world put provide spawn mount on emit data update-data each part resource when if fail platform-case try loop par await
                     for-literal case-literal define-plugin define-template define-literal define-plugin-template
                     literal-append literal-join
                     field record list present? js eq? not else <-))
  (define (check-name! who n)
    (when (memq (syntax-e n) reserved)
      (raise-syntax-error who (format "~a 是语言的形式, 不能用作名字" (syntax-e n)) n)))
  (define (literal? d) (or (string? d) (exact-integer? d) (boolean? d)))
  ;; 语句块参数写成 (b ...)
  (define (block-param p)
    (define l (syntax->list p))
    (and l (= (length l) 2) (identifier? (car l)) (eq? (syntax-e (cadr l)) '...) (car l)))
  (define (param-id p) (if (identifier? p) p (block-param p)))
  (define (template-ref id) (let ([v (syntax-local-value id (λ () #f))]) (and (tmpl? v) v)))
  ;; 展开栈: 模板体展开出的语法节点带属性 edsl-tmpl = ((模板名 调用的行 模板定义的位置) ...), 里层在前
  (define (stack-note stx)
    (define fr (and (syntax? stx) (syntax-property stx 'edsl-tmpl)))
    (if (pair? fr)
        (string-append " (展开自 "
                       (string-join (for/list ([f fr]) (format "模板 ~a, 第 ~a 行调用" (car f) (or (cadr f) "?"))) " <- ")
                       ")")
        ""))
  ;; 代入: env 是 ((参数 . (one . 语法)) | (参数 . (many . 语法列表)) ...), 参数按 bound-identifier=? 认;
  ;; tag 不是 #f 时, 不是代入进来的每个节点都带上展开栈
  ;; 子形式后面跟 ... 时 (同 syntax-rules): 子形式里出现的语句块参数要一样长, 第 i 次展开把它们都换成第 i 项
  (define (subst stx env tag)
    (define (look env id) (for/first ([b env] #:when (bound-identifier=? (car b) id)) (cdr b)))
    (define (mark s) (if tag (syntax-property s 'edsl-tmpl tag) s))
    (define (ellipsis? s) (and (identifier? s) (eq? (syntax-e s) '...)))
    ;; s 里出现的语句块参数: ((参数 . 实参列表) ...)
    (define (blocks-in env s)
      (let collect ([s s] [acc '()])
        (cond
          [(identifier? s)
           (define b (look env s))
           (if (and b (eq? (car b) 'many) (not (assoc s acc bound-identifier=?))) (cons (cons s (cdr b)) acc) acc)]
          [(syntax->list s) => (λ (l) (for/fold ([acc acc]) ([x l]) (collect x acc)))]
          [else acc])))
    (let loop ([s stx] [env env])
      (cond
        [(identifier? s)
         (define b (look env s))
         (cond [(not b) (mark s)]
               [(eq? (car b) 'one) (cdr b)]
               [else (raise-syntax-error 'define-template (format "语句块参数 ~a 要写成 ~a ... (或写在后面跟 ... 的子形式里)" (syntax-e s) (syntax-e s)) s)])]
        [(syntax->list s)
         => (λ (l)
              (define out
                (let walk ([l l])
                  (cond
                    [(null? l) '()]
                    [(and (pair? (cdr l)) (ellipsis? (cadr l)))
                     (define bs (reverse (blocks-in env (car l))))
                     (cond
                       [(null? bs) (cons (loop (car l) env) (walk (cdr l)))]
                       [else
                        (define n (length (cdar bs)))
                        (for ([b bs])
                          (unless (= (length (cdr b)) n)
                            (raise-syntax-error 'define-template
                                                (format "语句块参数 ~a 与 ~a 在同一个 ... 里, 实参要一样长 (~a 与 ~a 项)"
                                                        (syntax-e (car (car bs))) (syntax-e (car b)) n (length (cdr b)))
                                                (car l))))
                        (append (for/list ([i n])
                                  (loop (car l) (append (for/list ([b bs]) (cons (car b) (cons 'one (list-ref (cdr b) i)))) env)))
                                (walk (cddr l)))])]
                    [else (cons (loop (car l) env) (walk (cdr l)))])))
              (mark (datum->syntax s out s s)))]
        [else (mark s)])))
  ;; (literal-append 片段 ...) 与 (literal-join 分隔 片段 ...) -> 字符串字面量 (s 里各处都折起来)
  (define (literal-piece who p)
    (define d (syntax-e p))
    (cond [(string? d) d]
          [(exact-integer? d) (number->string d)]
          [(symbol? d) (symbol->string d)]
          [else (raise-syntax-error who "片段要是字符串、整数或名字 (生成时的字面量)" p)]))
  (define (fold-literals s)
    (cond
      [(syntax->list s)
       => (λ (l)
            (define l2 (map fold-literals l))
            (define h (and (pair? l2) (identifier? (car l2)) (syntax-e (car l2))))
            (case h
              [(literal-append)
               (datum->syntax s (apply string-append (for/list ([p (cdr l2)]) (literal-piece h p))) s s)]
              [(literal-join)
               (unless (and (pair? (cdr l2)) (string? (syntax-e (cadr l2))))
                 (raise-syntax-error h "要写成 (literal-join 分隔的字符串 片段 ...)" s))
               (datum->syntax s (string-join (for/list ([p (cddr l2)]) (literal-piece h p)) (syntax-e (cadr l2))) s s)]
              [else (datum->syntax s l2 s s)]))]
      [else s]))
  ;; 模板调用 call = (t a ...) -> 展开出的语句列表
  (define (expand-template T call)
    (define parts (syntax->list call))
    (define t (car parts))
    (define args (cdr parts))
    (define frames (or (syntax-property call 'edsl-tmpl) '()))
    ;; 不许递归: 模板体里只能调用定义在这个模板之前的模板, 插件体里只能调用定义在调用处之前的
    (define here (if (pair? frames) (caddr (car frames)) (syntax-position call)))
    (when (and here (>= (tmpl-pos T) here))
      (raise-syntax-error (tmpl-name T)
                          (if (and (pair? frames) (eq? (car (car frames)) (tmpl-name T)))
                              (format "模板 ~a 调用了自己: 模板不许递归" (tmpl-name T))
                              (format "模板 ~a 定义在这之后: 只能调用之前定义的模板 (不许递归)" (tmpl-name T)))
                          t))
    (define intro (make-syntax-introducer))
    (define env (bind-args (tmpl-name T) (syntax->list (intro (tmpl-params T))) args call))
    (define tag (cons (list (tmpl-name T) (syntax-line call) (tmpl-pos T)) frames))
    (syntax->list (subst (intro (tmpl-body T)) env tag)))
  ;; 形参 (已加上模板的作用域) 与实参 -> 代入的 env
  (define (bind-args who params args call)
    (unless (= (length params) (length args))
      (raise-syntax-error who (format "模板 ~a 要 ~a 个实参, 给了 ~a 个" who (length params) (length args)) call))
    (for/list ([p params] [a args])
      (when (and (identifier? a) (let ([v (syntax-local-value a (λ () #f))]) (or (tmpl? v) (ptmpl? v))))
        (raise-syntax-error who (format "模板 ~a 不能当实参传" (syntax-e a)) a))
      (cond
        [(identifier? p) (cons p (cons 'one a))]
        [else
         (define l (syntax->list a))
         (unless l
           (raise-syntax-error who (format "参数 ~a 是语句块, 实参要写成 (...) 的一个括号" (syntax-e (block-param p))) a))
         (cons (block-param p) (cons 'many l))])))
  ;; 插件名: 片段 (名字、字符串、整数) 拼起来; 写成一个名字即它本身. ctx 给名字的词法上下文 (调用处, 所以模块里看得见)
  (define (plugin-name-of frags ctx [loc frags])
    (define parts (if (identifier? frags) (list frags) (or (syntax->list frags) (list frags))))
    (define str
      (apply string-append
             (for/list ([f parts])
               (define d (syntax-e f))
               (cond [(symbol? d) (symbol->string d)]
                     [(string? d) d]
                     [(exact-integer? d) (number->string d)]
                     [else (raise-syntax-error 'plugin-name "插件名的片段要是名字、字符串或整数 (生成时的字面量)" f)]))))
    (when (equal? str "") (raise-syntax-error 'plugin-name "插件名是空的" frags))
    (datum->syntax ctx (string->symbol str) loc))
  ;; 顶层的插件模板调用 call = (t a ...) -> (define-plugin 名字 选项与语句 ...), 位置取调用处
  (define (expand-plugin-template T call)
    (define parts (syntax->list call))
    (unless parts (raise-syntax-error (ptmpl-name T) "插件模板要写成 (名字 实参 ...)" call))
    (define here (syntax-position call))
    (when (and here (>= (ptmpl-pos T) here))
      (raise-syntax-error (ptmpl-name T)
                          (format "插件模板 ~a 定义在这之后: 只能调用之前定义的模板" (ptmpl-name T)) (car parts)))
    (define intro (make-syntax-introducer))
    (define env (bind-args (ptmpl-name T) (syntax->list (intro (ptmpl-params T))) (cdr parts) call))
    (define tag (list (list (ptmpl-name T) (syntax-line call) (ptmpl-pos T))))
    (define name (plugin-name-of (subst (intro (ptmpl-frags T)) env tag) call call))
    (define body (syntax->list (subst (intro (ptmpl-body T)) env tag)))
    (datum->syntax call (list* (datum->syntax call 'define-plugin) name body) call))
  ;; for-literal 的表 -> 字面量的语法列表
  (define (literal-values src)
    (define vals
      (cond
        [(identifier? src)
         (define v (syntax-local-value src (λ () #f)))
         (unless (litt? v)
           (raise-syntax-error 'for-literal (format "~a 不是 define-literal 定义的字面量表: 只能对生成时的字面量循环" (syntax-e src)) src))
         (syntax->list (litt-vals v))]
        [(syntax->list src) => values]
        [else (raise-syntax-error 'for-literal "要遍历的要是字面量表的名字或写出的字面量列表" src)]))
    (for ([v vals])
      (unless (literal? (syntax-e v)) (raise-syntax-error 'for-literal "表里只能是字面量 (字符串、整数、布尔)" v)))
    vals))

(begin-for-syntax
  (define (check-params! who name ps)
    (check-name! who name)
    (for ([p ps])
      (unless (param-id p)
        (raise-syntax-error who "参数要是名字, 或写成 (b ...) 的语句块" p))
      (check-name! who (param-id p)))
    (let loop ([ids (map param-id ps)])
      (when (pair? ids)
        (when (for/or ([o (cdr ids)]) (bound-identifier=? o (car ids)))
          (raise-syntax-error who (format "参数 ~a 写了两次" (syntax-e (car ids))) (car ids)))
        (loop (cdr ids))))))

(define-syntax (define-template stx)
  (syntax-parse stx
    [(_ (name:id p ...) body ...+)
     (check-params! 'define-template #'name (syntax->list #'(p ...)))
     (with-syntax ([pos (syntax-position stx)] [line (syntax-line stx)])
       #'(define-syntax name (tmpl 'name 'pos 'line (quote-syntax (p ...)) (quote-syntax (body ...)))))]))

;; 插件模板: #:name 之后是 define-plugin 的选项与语句, 原样代入
(define-syntax (define-plugin-template stx)
  (syntax-parse stx
    [(_ (name:id p ...) #:name frags rest ...)
     (check-params! 'define-plugin-template #'name (syntax->list #'(p ...)))
     (with-syntax ([pos (syntax-position stx)] [line (syntax-line stx)])
       #'(define-syntax name (ptmpl 'name 'pos 'line (quote-syntax (p ...)) (quote-syntax frags) (quote-syntax (rest ...)))))]))

;; 顶层的 case-literal: 按字面量选一组顶层形式
(define-syntax (top-case-literal stx)
  (syntax-parse stx
    [(_ v c ...)
     (unless (literal? (syntax-e #'v))
       (raise-syntax-error 'case-literal "要选的不是字面量: 只能按生成时的字面量 (for-literal 的变量、模板的实参) 选" #'v))
     (define chosen
       (for/or ([c (syntax->list #'(c ...))])
         (syntax-parse c
           #:datum-literals (else)
           [(else f ...) (syntax->list #'(f ...))]
           [((l ...) f ...)
            (and (member (syntax-e #'v) (map syntax-e (syntax->list #'(l ...)))) (syntax->list #'(f ...)))])))
     (unless chosen
       (raise-syntax-error 'case-literal (format "~s 没有匹配的子句, 也没有 else" (syntax-e #'v)) #'v))
     (with-syntax ([(f* ...) chosen]) #'(begin f* ...))]))

;; 顶层的 for-literal: 对每个字面量代入, 展开成顶层形式 (插件、插件模板的调用)
(define-syntax (top-for-literal stx)
  (syntax-parse stx
    [(_ ([m:id src]) form ...)
     (define forms (syntax->list #'(form ...)))
     (with-syntax ([(f* ...) (append* (for/list ([v (literal-values #'src)])
                                         (for/list ([f forms]) (subst f (list (cons #'m (cons 'one v))) #f))))])
       #'(begin f* ...))]))

(define-syntax (define-literal stx)
  (syntax-parse stx
    [(_ name:id (v ...))
     (check-name! 'define-literal #'name)
     (for ([v (syntax->list #'(v ...))])
       (unless (literal? (syntax-e v)) (raise-syntax-error 'define-literal "表里只能是字面量 (字符串、整数、布尔)" v)))
     #'(define-syntax name (litt (quote-syntax (v ...))))]))
