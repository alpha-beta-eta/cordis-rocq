#lang racket/base
;;; gen.rkt —— 对一个插件模块运行三个解释, 写出 out/racket/<名字>.{ast,analysis,js}.
;;; 用法: racket gen.rkt examples.rkt [平台]
;;; 给了平台 (linux、win32、darwin) 时按它生成, 写出 out/racket/<名字>.<平台>.{ast,analysis,js};
;;; 不给时按 linux 生成, 文件名不带平台 (edsl/PROTOTYPE.md 10.28).
;;; 开头给 --out <目录> 时写到那里, 不写 out/racket/ (pack.mjs 用). JS 仍按 ../../runtime/ 引用运行时, 位置由调用者摆好.
;;; 分析报告另写成插件作者的话 (explain.rkt), 带 define-plugin 的位置: out/racket/<名字>.report.
;;; 分析出错的插件不生成 JS, 把报告里的错误打到标准错误, 退出码为 1. JS 旁边写 <名字>.js.map (source map, 指回 EDSL 源码).

(require racket/string racket/file racket/list racket/path "sym.rkt" "explain.rkt")

;; 输出目录; #f 即 out/racket/
(define out-dir (make-parameter #f))

(define (main file [platform #f])
  (parameterize ([current-platform (or platform "linux")])
    (generate file platform)))

(define (generate file platform)
  (define ps (dynamic-require (path->complete-path file) 'plugins))
  (define base (string-append (path->string (path-replace-extension (file-name-from-path file) #""))
                              (if platform (string-append "." platform) "")))
  (define out (or (out-dir) (build-path (current-directory) 'up "out" "racket")))
  (make-directory* out)
  (define lines+errs (for/list ([p ps]) (let-values ([(l e s) (analyze p)]) (cons l e))))
  (define link (link-check ps))
  (define bad? (or (ormap (λ (le) (pair? (cdr le))) lines+errs)
                   (ormap (λ (l) (regexp-match? #rx"^(cycle:|local |ksub |spawn )" l)) link)))
  (define (write! ext s) (display-to-file s (build-path out (string-append base ext)) #:exists 'replace))
  (write! ".analysis" (string-append (string-join (append (map car lines+errs) link) "\n") "\n"))
  (write! ".ast" (string-append (string-join (map render-ast ps) "\n") "\n"))
  (display (file->string (build-path out (string-append base ".analysis"))))
  ;; 作者的话: 位置是 define-plugin 的 文件:行, 文件相对当前目录
  (define by-name (for/hash ([p ps]) (values (plugin-name p) p)))
  (define (where n)
    (define loc (let ([p (hash-ref by-name n #f)]) (and p (plugin-loc p))))
    (and loc (format "~a:~a" (rel-url (current-directory) (car loc)) (cadr loc))))
  (define report (explain (append (map car lines+errs) link) where))
  (write! ".report" (string-append (string-join report "\n") (if (null? report) "" "\n")))
  (cond [bad? (for ([m report] #:when (regexp-match? #rx"错误: " m)) (eprintf "~a\n" m))
              (eprintf "分析未通过, 不生成 JS\n") (exit 1)]
        [else
         ;; JS 带 source map (edsl/EDSL.md 7): 每条生成的语句指回 EDSL 源码; map 里的源文件相对 out/racket/
         (define-values (js jsmap)
           (render-js-module/map ps (string-append base ".js")
                                 (λ (src) (rel-url (simplify-path out) src))))
         (write! ".js" js)
         (write! ".js.map" jsmap)]))

;; 源文件相对 dir 的路径, 以 / 分隔 (source map 的 sources)
(define (rel-url dir src)
  (string-join (for/list ([e (explode-path (find-relative-path dir (simplify-path src)))])
                 (if (path? e) (path->string e) ".."))
               "/"))

(let ([args (vector->list (current-command-line-arguments))])
  (if (and (pair? args) (equal? (car args) "--out"))
      (parameterize ([out-dir (path->complete-path (string->path (cadr args)))]) (apply main (cddr args)))
      (apply main args)))
