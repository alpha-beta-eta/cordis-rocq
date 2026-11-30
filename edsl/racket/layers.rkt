#lang s-exp "lang.rkt"
;;; 分层 (docs/LAYERS.md) 的示例插件, 宿主是测试用的 lab (../hosts/lab.json, ../runtime/lab.js): knob 是值层目标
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
