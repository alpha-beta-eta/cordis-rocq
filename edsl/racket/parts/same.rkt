#lang racket/base
;;; same.rkt —— 核对用依赖块写的插件与手写子插件的那一版生成同样的程序 (edsl/PARTS.md 第 11 节第 1 步的过关条件).
;;; 用法: racket parts/same.rkt 手写.ast 块.ast 外层 私有键 字段 [捕获的变量]
;;; 手写版的子插件叫 外层-n, 从私有键读 record, 取 字段; 块版的叫 外层/n, 从 外层/n%env 读, 取捕获的变量. 允许的差别只有:
;;;   子插件: 插件名、环境键的名字、字段名;
;;;   外层: 上述名字, 以及传句柄的 provide 写在哪里、有几个 (它不绑定变量, 去掉以后其余要逐项相同).
;;; .ast 一行一个 S 表达式 (sym.rkt 的 render-ast), 用 read 读.

(require racket/match racket/list racket/string)

(define-values (hand-file part-file outer key fld var)
  (match (vector->list (current-command-line-arguments))
    [(list h p o k f v) (values h p o k f v)]
    [_ (raise-user-error "用法: racket parts/same.rkt 手写.ast 块.ast 外层 私有键 字段 捕获的变量")]))

(define (plugins file)
  (for/hash ([p (call-with-input-file file (λ (in) (for/list ([x (in-port read in)]) x)))])
    (values (cadr p) p)))
(define hand (plugins hand-file))
(define part (plugins part-file))

(define (env-key? k) (and (string-prefix? k (string-append outer "/")) (string-suffix? k "%env")))
(define (bad fmt . xs) (raise-user-error (string-append "不同: " (apply format fmt xs))))

;; 去掉传句柄的 provide, 核对它给出的只是那个句柄
(define (strip t mine? f)
  (match t
    [(list 'provide (? mine? k) e rest)
     (unless (match e [`(record (,(== f) (var ,_))) #t] [_ #f]) (bad "~a 给出的是 ~s" k e))
     (strip rest mine? f)]
    [(? pair?) (cons (strip (car t) mine? f) (strip (cdr t) mine? f))]
    [_ t]))
;; 块版的名字换成手写版的
(define (rename t)
  (match t
    [`(field (var x1) ,(== var)) `(field (var x1) ,fld)]
    [(? string?) (cond [(env-key? t) key]
                       [(string-prefix? t (string-append outer "/")) (string-append outer "-" (substring t (add1 (string-length outer))))]
                       [else t])]
    [(? pair?) (cons (rename (car t)) (rename (cdr t)))]
    [_ t]))
(define (without-provide p)
  (for/list ([x p]) (match x [(list 'provide (? string? ks) ...) (cons 'provide (remove-duplicates (remove* (list key) (map rename ks))))] [_ x])))

(define subs (filter (λ (n) (string-prefix? n (string-append outer "/"))) (hash-keys part)))
(unless (= (hash-count part) (add1 (length subs))) (bad "块版里有别的插件: ~a" (hash-keys part)))
(define hand-subs (filter (λ (n) (string-prefix? n (string-append outer "-"))) (hash-keys hand)))
(unless (equal? (sort (map rename subs) string<?) (sort hand-subs string<?)) (bad "子插件 ~a 与 ~a" subs hand-subs))
(for ([n (sort subs string<?)])
  (unless (equal? (rename (hash-ref part n)) (hash-ref hand (rename n)))
    (bad "子插件 ~a:\n~s\n~s" n (hash-ref part n) (hash-ref hand (rename n)))))
(define po (rename (without-provide (strip (hash-ref part outer) env-key? var))))
(define ho (without-provide (strip (hash-ref hand outer) (λ (k) (equal? k key)) fld)))
(unless (equal? po ho) (bad "外层:\n~s\n~s" po ho))
(printf "~a: ~a 个块与手写的子插件相同 (~a), 外层只差传句柄的 provide\n" outer (length subs) (string-join (sort subs string<?) " "))
