#lang racket/base
;;; roundtrip.rkt —— parts.rkt 的往返测试: 把程序体物化成项再解释回去, AST、分析、JS 与 source map 都要与原来的相同.
;;; 用法 (在 edsl/racket 下): racket parts/roundtrip.rkt 模块.rkt ...
(require racket/list "../sym.rkt" "../parts.rkt")

(define (outputs ps)
  (define-values (js jsmap) (render-js-module/map ps "m.js" values))
  (list (map render-ast ps) (for/list ([p ps]) (let-values ([(l e s) (analyze p)]) (list l e s))) (link-check ps) js jsmap))
;; 程序里用到的构造子 (AST 的头), 看覆盖了多少
(define heads (make-hash))
(define (count! x)
  (when (pair? x)
    (when (symbol? (car x)) (hash-set! heads (car x) #t))
    (for-each count! (filter pair? x))))

(define n 0)
(for ([f (current-command-line-arguments)])
  (define ps (dynamic-require (path->complete-path f) 'plugins))
  (define before (outputs ps))
  (for ([p ps]) (count! (read (open-input-string (render-ast p)))))
  (for ([p ps]) (set-plugin-body! p (roundtrip-body p)))
  (for ([a before] [b (outputs ps)] [what '(AST 分析 链接 JS map)])
    (unless (equal? a b) (raise-user-error (format "~a: 往返后 ~a 不同" f what))))
  (set! n (+ n (length ps))))
(define want '(done fail read read? ext observe put provide spawn mount on each emit entry data update-data resource if seq try loop par await
               var lit field record list present js eq not))
(define miss (remove* (hash-keys heads) want))
(unless (null? miss) (raise-user-error (format "这些构造子没有测到: ~a" miss)))
(printf "~a 个插件物化再解释回去, 三个解释的输出不变, 签名的 ~a 种构造子都测到\n" n (length want))
