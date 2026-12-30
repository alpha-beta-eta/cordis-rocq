#lang s-exp "../racket/lang.rkt"
;;; 教程 (../TUTORIAL.md) 的插件, 按章节排列. 生成: 在 racket/ 下 racket gen.rkt tutorial.rkt,
;;; 运行: node tutorial/run.js out/racket/tutorial.js (check.sh 都做).

;;; 第 1 节: 第一个插件 ---------------------------------------------------

;; 工具表: 提供键 tools 并导出, 别的插件登记工具就是往 tools 里 put 一份贡献.
(define-plugin tools-host
  #:export (tools)
  (provide tools (record [kind "tools"])))

;; 登记一个工具. exec 是载荷闭包: 加载时不运行, 宿主第一次调用时才构造.
(define-plugin hello
  #:inject (tools)
  (put tools (record [name "hello"] [public #t]
                     [exec (js "tutorial/payload/greet.js" "Hello")])))

;;; 第 2 节: 依赖与分支 ---------------------------------------------------

(define-plugin settings
  #:export (settings)
  (provide settings (record [loud #f] [word "Hi"])))

;; settings 是可选依赖: 不在时照样加载, 在场集变了就重新加载. 分支只能按操作的结果.
(define-plugin greeter
  #:inject (tools)
  #:optional (settings)
  (s <- read settings)
  (if (present? s)
      ((if (field s loud)
           ((put tools (record [name "greet"] [public #t] [exec (js "tutorial/payload/greet.js" "HELLO")])))
           ((put tools (record [name "greet"] [public #t] [exec (js "tutorial/payload/greet.js" (field s word))])))))
      ((put tools (record [name "greet"] [public #t] [exec (js "tutorial/payload/greet.js" "Hello")])))))

;;; 第 3 节: 资源、私有键、子插件与依赖块 ---------------------------------

;; 子插件: 经 #:local 读祖先私有地提供的 book, 登记两个共用同一份资源的工具.
(define-plugin journal-tools
  #:inject (tools)
  #:local (book)
  (b <- read book)
  (put tools (record [name "write"] [public #t] [exec (js "tutorial/payload/write.js" (field b store))]))
  (put tools (record [name "list"] [public #t] [exec (js "tutorial/payload/list.js" (field b store))])))

;; 获取一份资源 (句柄 st), 私有地提供 book (不导出: 只有自己 spawn 的子孙看得见), 再 spawn 子插件.
(define-plugin journal
  #:inject (tools)
  #:provide (book)
  (st <- resource "tutorial/payload/store.js" "diary")
  (provide book (record [title "diary"] [store st]))
  (spawn journal-tools))

;; 同样的东西用依赖块写: 不必另起插件, 也不必起私有键, 块里直接用外面的 st.
(define-plugin notebook
  #:inject (tools)
  (st <- resource "tutorial/payload/store.js" "notebook")
  (part tools
    #:inject (tools)
    (put tools (record [name "jot"] [public #t] [exec (js "tutorial/payload/write.js" st)]))
    (put tools (record [name "jotted"] [public #t] [exec (js "tutorial/payload/list.js" st)]))))

;;; 第 4 节: 事件 ----------------------------------------------------------

;; 收到宿主发出的 note/added, 转发成 reminder/due.
(define-plugin relay
  (on "note/added" (ev)
    (emit "reminder/due" (record [title (field ev title)]))))

;; 每收到一次 reminder/due 起一个反应子 fiber, 登记一个以笔记标题为名的工具; 插件卸载时一并撤掉.
(define-plugin reminder
  #:inject (tools)
  (on "reminder/due" (ev)
    (put tools (record [name (field ev title)] [public #t]
                       [exec (js "tutorial/payload/greet.js" "Remember")]))))

;;; 第 5 节: 外部世界与持久数据 ---------------------------------------------

;; 向外部世界问一次今天的寄语, 按回答分支. 一次运行里同一个请求同一个回答.
(define-plugin motd
  #:inject (tools)
  (m <- read (world (record [kind "setting"] [key "motd"])))
  (when (field m enabled)
    (put tools (record [name "motd"] [public #t] [exec (js "tutorial/payload/greet.js" (field m text))]))))

;; 持久数据: 写即更新, 运行时按新数据重启插件.
(define-plugin counter
  #:inject (tools)
  #:data ([count int 0])
  (d <- read data)
  (put tools (record [name "count"] [public #t] [exec (js "tutorial/payload/show.js" "count" (field d count))]))
  (on "count/set" (ev)
    (update-data [count (field ev n)])))
