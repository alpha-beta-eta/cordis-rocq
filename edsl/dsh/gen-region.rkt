#lang racket/base
;;; gen-region.rkt —— 改写程序的生成器 (context/gen-program.rkt、ops/gen-program.rkt) 共用的部分.
;;;
;;; 两个改写的部件几乎一样, 只差依赖、登记的东西与平台, 程序 (../racket/dsh.rkt 与 ../ocaml/dsh_plugins.ml 里各一段)
;;; 从生成器里的数据生成. 生成的段落在源文件里用整行的标记圈出来, 标记之间整段属于生成器:
;;;   splice!  把生成的文本写进标记之间; 带 --check 时只核对, 与文件里的不同即报错退出 (check.sh 用它查手改).
;;; 两版输出逐字相同查的是两个前端解释一致; 数据记得对不对, 由引擎核对清单与真实宿主上的对照来查.

(require racket/string racket/file)
(provide splice! check-mode? cat q qlist group)

(define (check-mode?) (member "--check" (vector->list (current-command-line-arguments))))

(define (cat . xs) (apply string-append xs))
(define (q s) (format "\"~a\"" s))
;; Racket 的 (list "a" "b")
(define (qlist xs) (cat "(list" (apply cat (for/list ([x xs]) (cat " " (q x)))) ")"))
;; 依赖的组: "a,b"
(define (group deps) (string-join deps ","))

;; file 里 begin 与 end 两行之间换成 body (body 以换行结尾); check? 时只核对. 返回 #t 表示文件已是最新.
(define (splice! file begin end body check?)
  (define s (file->string file))
  (define (find mark)
    (define m (regexp-match-positions (regexp (cat "(?m:^" (regexp-quote mark) "$)")) s))
    (unless m (error 'splice! (format "~a 里没有标记: ~a" file mark)))
    (caar m))
  (define a (find begin))
  (define b (find end))
  (define head (substring s 0 (+ a (string-length begin) 1)))
  (define new (cat head body (substring s b)))
  (cond
    [(equal? new s) (printf "~a: 最新\n" file) #t]
    [check? (eprintf "~a: 生成的段落与数据不符 (~a); 改数据后重新运行生成器, 不要手改\n" file begin) #f]
    [else (call-with-output-file file #:exists 'truncate (λ (o) (write-string new o))) (printf "~a: 已重新生成\n" file) #t]))
