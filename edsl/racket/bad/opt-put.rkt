#lang s-exp "../lang.rkt"
;; 往可选依赖 put, 却不在 (if (present? x) ...) 的 then 分支里: connection 缺席时这一步找不到它, 演算以 EUnresolved
;; 失败 (Ext/Optional.v: 只有在场的可选键进入视图). 分析器拒绝; 写进 (when (present? c) ...) 就通过 (见 ../dsh.rkt 的
;; edsl-token-diet-carrier)
(define-plugin opt-put
  #:host dsh
  #:optional (connection)
  (c <- read? connection)
  (put connection (record [channel "/x"] [handler (js "p.cjs")])))
