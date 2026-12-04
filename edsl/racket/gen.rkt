#lang racket/base
;;; gen.rkt —— 对一个插件模块运行三个解释, 写出 out/racket/<名字>.{ast,analysis,js}.
;;; 用法: racket gen.rkt examples.rkt [平台]
;;; 给了平台 (linux、win32、darwin) 时按它生成, 写出 out/racket/<名字>.<平台>.{ast,analysis,js};
;;; 不给时按 linux 生成, 文件名不带平台 (docs/EDSL.md 10.28).
;;; 分析出错的插件不生成 JS, 退出码为 1.

(require racket/string racket/file racket/list racket/path "sym.rkt")

(define (main file [platform #f])
  (parameterize ([current-platform (or platform "linux")])
    (generate file platform)))

(define (generate file platform)
  (define ps (dynamic-require (path->complete-path file) 'plugins))
  (define base (string-append (path->string (path-replace-extension (file-name-from-path file) #""))
                              (if platform (string-append "." platform) "")))
  (define out (build-path (current-directory) 'up "out" "racket"))
  (make-directory* out)
  (define lines+errs (for/list ([p ps]) (let-values ([(l e s) (analyze p)]) (cons l e))))
  (define link (link-check ps))
  (define bad? (or (ormap (λ (le) (pair? (cdr le))) lines+errs)
                   (ormap (λ (l) (regexp-match? #rx"^(cycle:|local |ksub |spawn )" l)) link)))
  (define (write! ext s) (display-to-file s (build-path out (string-append base ext)) #:exists 'replace))
  (write! ".analysis" (string-append (string-join (append (map car lines+errs) link) "\n") "\n"))
  (write! ".ast" (string-append (string-join (map render-ast ps) "\n") "\n"))
  (display (file->string (build-path out (string-append base ".analysis"))))
  (cond [bad? (eprintf "分析未通过, 不生成 JS\n") (exit 1)]
        [else (write! ".js" (render-js-module ps))]))

(apply main (vector->list (current-command-line-arguments)))
