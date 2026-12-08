#lang s-exp "../lang.rkt"
;; 生成时的抽象 (docs/EDSL.md 10.50) 的正例. 展开后要与 hand.rkt 手写的程序逐字相同 (check.sh 比较两者的输出).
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
