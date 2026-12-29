#lang cordis-edsl
;;; 起点: 一个记笔记的插件. 两个工具; 有 webServer 时另有一个页面 /notes.
;;; 载荷路径相对项目目录. 生成与打包: node <edsl>/pack.mjs . , 然后 node test.mjs

(define-plugin notes-tools
  #:host dsh
  #:inject (tools)
  #:local (book)
  (b <- read book)
  (put tools (record [name "note_add"]
                     [description "Add a note."]
                     [parameters (record [type "object"]
                                         [properties (record [text (record [type "string"])])]
                                         [required (list "text")])]
                     [output (record [schema (record [type "string"])] [render (js "payload/notes.cjs" "render")])]
                     [execute (js "payload/notes.cjs" "add" (field b store))]))
  (put tools (record [name "note_list"]
                     [description "List the notes."]
                     [parameters (record [type "object"] [properties (record)])]
                     [output (record [schema (record [type "string"])] [render (js "payload/notes.cjs" "render")])]
                     [execute (js "payload/notes.cjs" "list" (field b store))])))

;; 要 webServer 的部分单独成一个子插件: webServer 不在时只有它等着, 来去都不影响外层, 笔记也不丢
(define-plugin notes-page
  #:host dsh
  #:inject (webServer)
  #:local (book)
  (b <- read book)
  (put webServer (record [kind "exact"] [path "/notes"] [handler (js "payload/notes.cjs" "page" (field b store))])))

(define-plugin notes
  #:host dsh
  #:provide (book)
  #:config ([title string "Notes"])
  (cfg <- read config)
  (s <- resource "payload/store.cjs" (field cfg title))
  (provide book (record [store s]))
  (spawn notes-tools)
  (spawn notes-page))
