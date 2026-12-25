#lang s-exp "lang.rkt"
;;; 带谓词的贡献 (edsl/PROTOTYPE.md 10.33), 分析器报出的经过否定的环 (10.51) 与提到公开名的私有条件 (10.52). 同一组插件在 ../ocaml/guards.ml 中用
;;; OCaml 版写了一遍, 两边生成的 AST、分析与 JS 应逐字相同.

(define-plugin tools-host
  #:export (tools)
  (provide tools (record [kind "tools"])))

;; 分层的否定: 没有 exa 时 ls 用 plain. 不报.
(define-plugin exa
  #:inject (tools)
  (put tools (record [name "exa"] [public #t])))
(define-plugin plain
  #:inject (tools)
  (put tools (record [name "ls"] [public #t] [when (record [not "exa"])])))

;; 只有正条件的环: 取最小不动点 (两个都不生效), 是良定的, 不报.
(define-plugin ring
  #:inject (tools)
  (put tools (record [name "p"] [public #t] [when "q"]))
  (put tools (record [name "q"] [public #t] [when (record [has "p"])])))

;; 经过否定的环: x 要没有 y, y 要有 w 且没有 x. 依赖 x 的 z 也读作 unstratified.
(define-plugin left
  #:inject (tools)
  (put tools (record [name "x"] [public #t] [when (record [not "y"])])))
(define-plugin right
  #:inject (tools)
  (put tools (record [name "y"] [public #t] [when (record [all (list "w" (record [not "x"]))])])))
(define-plugin follower
  #:inject (tools)
  (put tools (record [name "z"] [public #t] [when (record [any (list "x" "ls")])])))

;; 私有名的环: 私有名的守卫只看本插件的贡献, 节点带插件名.
(define-plugin solo
  #:inject (tools)
  (put tools (record [name "m"] [when (record [not (record [has "n"] [public #f])])]))
  (put tools (record [name "n"] [when (record [not (record [has "m"] [public #f])])])))

;; 私有名的条件提到公开名 exa: r 随别的插件往 exa 登记而变, 报 guard-public (10.52). s 的条件只提私有名, 不报.
(define-plugin peek
  #:inject (tools)
  (put tools (record [name "r"] [when "exa"]))
  (put tools (record [name "s"] [when (record [has "r"] [public #f])])))

;; 守卫不是字面量: 分析器不看它 (运行时照样按守卫的值分层).
(define-plugin opaque
  #:inject (tools)
  #:optional (config)
  (c <- read? config)
  (put tools (record [name "v"] [public #t] [when (field c guard)])))
