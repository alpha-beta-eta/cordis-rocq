#lang racket/base
;;; ana.rkt —— I1 对拍的分析器一侧 (difftest/i1/README 见 difftest/README.md "I1 检查的对拍").
;;; 把插件交给 edsl/racket/sym.rkt 的 analyze, 只取 I1 的两种报错 ("a path to done misses provide k",
;;; "... provides k twice"), 每个插件写一行 (case 名字 (提供的键 ...) (结论 ...) AST), 交给 cmp.ml 与抽取的检查比较.
;;; 用法:
;;;   racket ana.rkt ast 文件.ast ...        每行一个 (plugin ...) 的 AST (edsl/out/*/*.ast): 先解释回插件再分析
;;;   racket ana.rkt rkt 模块.rkt ...        模块的 plugins (含 edsl/racket/bad/ 里分析不过的)
;;;   racket ana.rkt random 个数 种子        随机程序 (只含与 I1 有关的结构, 表达式随意)
;;; AST 解释回插件时, 再渲染一遍的程序体要与原来的逐字相同 (解释忠实的自检), 不同则报错退出.

(require racket/list racket/string racket/port racket/file
         (file "../../edsl/racket/sym.rkt"))

;;; ------------------------------------------------------------------
;;; AST -> 插件: 程序体在 current-sym 下调用签名的方法
(define (lit-v v) (case v [(true) #t] [(false) #f] [else v]))
(define (dummy name) (plugin name #f '() '() '() '() '() '() (λ () (done/r))))

(define (ie e env)
  (define (r e) (ie e env))
  (case (car e)
    [(lit) (lit/r (lit-v (cadr e)))]
    [(var) (cdr (assq (cadr e) env))]
    [(field) (field/r (r (cadr e)) (caddr e))]
    [(record) (record/r (for/list ([kv (cdr e)]) (cons (car kv) (r (cadr kv)))))]
    [(list) (list/r (map r (cdr e)))]
    [(present) (present/r (r (cadr e)))]
    [(js) (js/r (cadr e) (map r (cddr e)))]
    [(eq) (eq/r (r (cadr e)) (r (caddr e)))]
    [(not) (not/r (r (cadr e)))]
    [else (error 'ie "unknown expression ~s" e)]))

(define (is s env)
  (define (bind x) (λ (v) (cons (cons x v) env)))
  (define (k1 x b) (λ (v) (is b ((bind x) v))))
  (define (scope sc x)
    ;; (scope 名字 表达式 (ports ...)) 或 (scope 名字 (ports ...))
    (and (pair? sc)
         (let* ([name (cadr sc)] [ports (cdr (last sc))])
           (if (= (length sc) 4)
               (list name (λ (xr) (ie (caddr sc) ((bind x) xr))) ports)
               (list name #f ports)))))
  (case (car s)
    [(done) (done/r)]
    [(fail) (fail/r (cadr s))]
    [(read) (read/r (cadr s) (k1 (caddr s) (cadddr s)))]
    [(read?) (read?/r (cadr s) (k1 (caddr s) (cadddr s)))]
    [(await) (await/r (cadr s) (k1 (caddr s) (cadddr s)))]
    [(ext observe) (ext/r (ie (cadr s) env) (k1 (caddr s) (cadddr s)) (eq? (car s) 'observe))]
    [(entry) (entry/r (k1 (cadr s) (caddr s)))]
    [(data) (data/r (k1 (cadr s) (caddr s)))]
    [(put) (put/r (cadr s) (ie (caddr s) env) (is (cadddr s) env))]
    [(provide) (provide/r (cadr s) (ie (caddr s) env) (is (cadddr s) env))]
    [(spawn mount) (spawn/r (dummy (cadr s)) (is (caddr s) env) (eq? (car s) 'mount))]
    [(emit) (emit/r (cadr s) (ie (caddr s) env) (is (cadddr s) env))]
    [(update-data) (update-data/r (ie (cadr s) env) (is (caddr s) env))]
    [(resource) (resource/r (cadr s) (for/list ([a (caddr s)]) (ie a env)) (k1 (cadddr s) (list-ref s 4)))]
    ;; (on 事件 x [作用域] h rest), (each x 作用域 h rest)
    [(on) (let*-values ([(ev x) (values (cadr s) (caddr s))]
                        [(sc h rest) (if (= (length s) 6)
                                         (values (list-ref s 3) (list-ref s 4) (list-ref s 5))
                                         (values #f (list-ref s 3) (list-ref s 4)))])
            (on/r ev (k1 x h) (is rest env) (scope sc x)))]
    [(each) (let ([x (cadr s)])
              (on/r #f (k1 x (list-ref s 3)) (is (list-ref s 4) env) (scope (caddr s) x)))]
    [(if) (if/r (ie (cadr s) env) (is (caddr s) env) (is (cadddr s) env))]
    [(seq) (seq/r (is (cadr s) env) (is (caddr s) env))]
    [(try) (try/r (is (cadr s) env) (is (caddr s) env))]
    [(loop) (loop/r (ie (cadr s) env) (caddr s) (k1 (cadddr s) (list-ref s 4)))]
    [(par) (par/r (for/list ([b (cdr s)]) (is b env)))]
    [else (error 'is "unknown statement ~s" s)]))

;; (plugin 名字 [(host h)] (inject ..) (local ..) (optional ..) (provide ..) (export ..) [data] [(rewind)] 程序体)
(define (ast->plugin a)
  (define (sec tag) (let ([x (assq tag (filter pair? (cddr a)))]) (if x (cdr x) '())))
  (define host (let ([h (sec 'host)]) (and (pair? h) (car h))))
  (define body (last a))
  (define p (plugin (cadr a) host (sec 'inject) (sec 'local) (sec 'optional) (sec 'provide)
                    (for/list ([e (sec 'export)]) (cons (car e) (cadr e))) '()
                    (λ () (is body '()))))
  (define d (assq 'data (filter pair? (drop-right (cddr a) 1))))
  (plugin-with-rewind
   (if d (plugin-with-data p (if (equal? (cdr d) '(inherit)) 'inherit (cdr d))) p)
   (and (member '(rewind) (cddr a)) #t)))

;;; ------------------------------------------------------------------
;;; 分析器的 I1 结论: ((键 miss|twice) ...), 排好序
(define (verdict p)
  (define-values (line errs spawns)
    (with-handlers ([exn:fail? (λ (e) (values "" (list (string-append "EXN " (exn-message e))) '()))])
      (analyze p)))
  (for ([e errs] #:when (string-prefix? e "EXN ")) (error 'verdict "~a: ~a" (plugin-name p) e))
  (sort (remove-duplicates
         (for*/list ([e errs]
                     [m (in-value (regexp-match #rx"^a path to done (misses provide (.*)|provides (.*) twice)$" e))]
                     #:when m)
           (if (caddr m) (list (caddr m) 'miss) (list (cadddr m) 'twice))))
        (λ (a b) (string<? (format "~s" a) (format "~s" b)))))

(define (emit-case p ast-str)
  (printf "(case ~a (~a) ~a ~a)\n" (sx->string (plugin-name p))
          (string-join (map sx->string (plugin-provide p)) " ")
          (sx->string (verdict p)) ast-str))

;;; ------------------------------------------------------------------
;;; 随机程序: 键 a b c (插件声明 a b 中的一部分), 有界循环的上界 0..2
(define (rnd-stmt d keys)
  (define (k) (list-ref keys (random (length keys))))
  (define (e) '(lit 1))
  (define (sub) (rnd-stmt (sub1 d) keys))
  (define x (string->symbol (format "v~a" (random 1000))))
  (if (<= d 0)
      (if (< (random 3) 2) '(done) '(fail "f"))
      (case (random 17)
        [(0) '(done)]
        [(1) '(fail "f")]
        [(2) `(read ,(k) ,x ,(sub))]
        [(3) `(read? ,(k) ,x ,(sub))]
        [(4) `(ext ,(e) ,x ,(sub))]
        [(5) `(put ,(k) ,(e) ,(sub))]
        [(6 7) `(provide ,(k) ,(e) ,(sub))]
        [(8) `(spawn "kid" ,(sub))]
        [(9) `(on "ev" ,x ,(sub) ,(sub))]
        [(10) `(emit "ev" ,(e) ,(sub))]
        [(11) `(if (eq (lit 1) (lit 2)) ,(sub) ,(sub))]
        [(12 13) `(seq ,(sub) ,(sub))]
        [(14) `(try ,(sub) ,(sub))]
        [(15) `(loop (list (lit 1)) ,(random 3) ,x ,(sub))]
        [(16) (if (zero? (random 2)) `(par ,(sub) ,(sub)) `(await ,(k) ,x ,(sub)))])))

(define (random-plugin i)
  (define prv (filter (λ (_) (zero? (random 2))) '("a" "b")))
  `(plugin ,(format "r~a" i) (inject) (local) (optional "a" "b" "c") (provide ,@prv) (export) ,(rnd-stmt 5 '("a" "b" "c"))))

;;; ------------------------------------------------------------------
(define (from-ast-line line)
  (define a (read (open-input-string line)))
  (define p (ast->plugin a))
  ;; 解释的自检: 渲染回来的程序体与原来的相同 (变量名按渲染顺序重新编号, 两边一致)
  (define back (last (read (open-input-string (render-ast p)))))
  (unless (equal? back (last a)) (error 'ana "~a: re-rendered body differs" (cadr a)))
  (emit-case p line))

(define (main mode . args)
  (case (string->symbol mode)
    [(ast) (for* ([f args] [line (file->lines f)] #:unless (string=? (string-trim line) ""))
             (from-ast-line line))]
    [(rkt) (for* ([f args] [p (dynamic-require (path->complete-path f) 'plugins)])
             (emit-case p (render-ast p)))]
    [(random) (random-seed (string->number (cadr args)))
              (for ([i (string->number (car args))])
                (define a (random-plugin i))
                ;; 随机 AST 的变量名不按渲染编号: 不做逐字自检, 用渲染出的 AST
                (define p (ast->plugin a))
                (emit-case p (render-ast p)))]))

(apply main (vector->list (current-command-line-arguments)))
