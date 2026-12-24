#lang s-exp "lang.rkt"
;;; 分层 (docs/extensions/LAYERS.md) 的示例插件, 宿主是测试用的 lab (../hosts/lab.json, ../runtime/lab.js): knob 是值层目标
;;; (值域 a b c), greet 是包装层目标. 同一组插件在 ../ocaml/layer_plugins.ml 中用 OCaml 版写了一遍,
;;; 两边生成的 AST 与 JS 应逐字相同. 测试在 ../test/layers.js (rt.js) 与 ../test/layers.mjs (真实 Cordis).

;; 两个插件各设 knob, 各包一层 greet: 同优先级时 knob 冲突 (用 base), greet 按标记排定内外
(define-plugin layer-a
  #:host lab
  #:inject (knob greet)
  (put knob (record [set "a"]))
  (put greet (record [wrap (js "payload/greet.js" "A")])))

(define-plugin layer-b
  #:host lab
  #:inject (knob greet)
  (put knob (record [set "b"]))
  (put greet (record [wrap (js "payload/greet.js" "B")])))

;; 与 layer-a 要同一个值: 不算冲突
(define-plugin layer-a2
  #:host lab
  #:inject (knob)
  (put knob (record [set "a"])))

;; 优先级高者胜出; 它的包装在最外层
(define-plugin layer-hi
  #:host lab
  #:inject (knob greet)
  (put knob (record [set "c"] [prio 5]))
  (put greet (record [wrap (js "payload/greet.js" "H")] [prio 5])))

;; 同一个插件对同一个目标的两层: 按 seq 排定, 先写的在外
(define-plugin layer-twice
  #:host lab
  #:inject (greet)
  (put greet (record [wrap (js "payload/greet.js" "T1")]))
  (put greet (record [wrap (js "payload/greet.js" "T2")])))

;; 只有一层: 在随机调度下与卸载交错, 实际值只看存活的层
(define-plugin layer-c
  #:host lab
  #:inject (knob)
  (put knob (record [set "c"])))

;; 组合层 (docs/extensions/LAYERS.md 2.3): mix 是组合目标, 每层只取一种角色, 拿不到 next.
;; 改参数与改结果: 参数后面追加 A, 结果前面加上 A
(define-plugin mix-a
  #:host lab
  #:inject (mix)
  (put mix (record [args (js "payload/mix.js" "args" "A")]))
  (put mix (record [result (js "payload/mix.js" "result" "A")])))

;; 认领第一个参数为 "B" 的调用, 优先级 1
(define-plugin mix-b
  #:host lab
  #:inject (mix)
  (put mix (record [claim (js "payload/mix.js" "claim" "B")] [run (js "payload/mix.js" "run" "B")] [prio 1])))

;; 认领同样的调用, 同优先级: 与 mix-b 同时在场是冲突, 两者都不截走调用
(define-plugin mix-b2
  #:host lab
  #:inject (mix)
  (put mix (record [claim (js "payload/mix.js" "claim" "B")] [run (js "payload/mix.js" "run" "B2")] [prio 1])))

;; 观察与环绕观察: 不改变结果
(define-plugin mix-o
  #:host lab
  #:inject (mix)
  (put mix (record [observe (js "payload/mix.js" "observe" "O")]))
  (put mix (record [around (js "payload/mix.js" "around" "O")])))

;; 接口要求 (sig): 层声明它对目标的要求, 与端口表里目标的 sig 核对, 不符则展开期 (字面量) 或 put 时被拒
;; 对象目标 obj (成员 greet 与 mix): 一次 put 原子地落到两个成员上, 两层的标记、优先级相同
(define-plugin layer-obj
  #:host lab
  #:inject (obj)
  (put obj (record [methods (record [greet (record [wrap (js "payload/greet.js" "J")])]
                                    [mix (record [result (js "payload/mix.js" "result" "J")])])]
                   [prio 2])))

;; 相对声明: 优先级是 0, 但声明在 layer-hi 之外, 所以排在优先级 5 的 layer-hi 外面
(define-plugin layer-out
  #:host lab
  #:inject (greet)
  (put greet (record [wrap (js "payload/greet.js" "K")] [outside (list "layer-hi")])))

(define-plugin layer-sig
  #:host lab
  #:inject (greet)
  (put greet (record [wrap (js "payload/greet.js" "S")] [sig (record [arity 1])])))
