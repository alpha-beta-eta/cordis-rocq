#lang s-exp "../lang.rkt"
;; 生成时的抽象 (edsl/PROTOTYPE.md 10.50) 的正例. 展开后要与 hand.rkt 手写的程序逐字相同 (check.sh 比较两者的输出).
(define-literal names ("alpha" "beta" "gamma"))

;; 卫生: 体里绑定的 x 是模板自己的, 不捕获调用处其后的 x
(define-template (tool n)
  (x <- read config)
  (put tools (record [name n] [run (js "x.js" "run" x)])))

;; 绑定参数: y 写在绑定的位置, 调用处其后的语句看得见它
(define-template (read-config y) (y <- read config))

;; 语句块参数
(define-template (guarded c (body ...)) (when c body ...))

;; 模板体调用之前定义的模板; 按字面量选
(define-template (named n)
  (case-literal n
    [("alpha") (tool "a")]
    [("beta" "gamma") (tool n) (tool "b")]
    [else (fail "no")]))

(define-plugin p
  #:inject (config tools)
  (x <- read config)
  (for-literal ([n names]) (named n))
  (read-config y)
  (guarded (field y enabled) ((put tools (record [name "y"] [run (js "x.js" "run" x y)]))))
  (for-literal ([k (1 2)]) (put tools (record [name "k"] [run (js "x.js" "k" k)]))))

;; 插件模板: 名字由片段拼成, 选项里也能代入 (语句块参数 extra 接在 #:inject 里); 体里调用之前定义的语句模板
(define-plugin-template (tool-plugin n (extra ...))
  #:name (tmpl-tool- n)
  #:inject (config tools extra ...)
  (tool n))

(tool-plugin "solo" (agents))
;; 顶层的 for-literal 展开出多个插件
(for-literal ([n names]) (tool-plugin n ()))

;; spawn 按拼成的名字
(define-plugin q
  #:inject (config tools agents)
  (spawn (tmpl-tool- "solo"))
  (for-literal ([n names]) (spawn (tmpl-tool- n))))

;; (子形式 ...) 对语句块参数逐个展开; literal-join/literal-append 拼成字面量 (叶子语句里与条件里); 顶层的 case-literal
(define-plugin-template (reader suf (ks ...))
  #:name (tmpl-reader- suf)
  #:inject (tools ks ...)
  (ks <- read ks) ...
  (put tools (record [name (literal-join "," ks ...)] [run (js "x.js" "run" (record [ks ks] ...))]))
  (when (eq? (literal-append "a" suf) "aone") (put tools (record [name "w"]))))

(reader one (config))
(for-literal ([n names])
  (case-literal n
    [("beta") (reader beta (config agents))]
    [else]))
