#lang s-exp "../lang.rkt"
;; 用 #:late 改写的三个插件 (edsl/PARTS.md 第 4 节): 不再有手写的 live 子插件, 也不用载荷 part.cjs. 来历与其余注释见 ../dsh.rkt.
;; test/compare.mjs 设 COMPARE_PARTS=late、test/onebot.mjs 设 OB_LATE=1、test/skills.mjs 设 SM_LATE=1 时跑这一版.

;; dsh-agent-compare 3.3.0 宿主半侧
(define-plugin edsl-agent-compare
  #:host dsh
  #:inject (agents events)
  #:optional (subagents)
  #:late (sandbox commands sessionController profileContext workingDirectory llm)
  (a <- read agents)
  (s <- read subagents)
  (sa <- read sandbox)
  (co <- read commands)
  (se <- read sessionController)
  (pr <- read profileContext)
  (wo <- read workingDirectory)
  (ll <- read llm)
  (e <- resource "dsh/compare/root.cjs"
       (record [tools (list "agent_compare_start" "agent_compare_status")]
               [events (list "system-prompt/assemble" "agent/pre-step")]
               [injects (list "commands" "webServer+connection")])
       (record [agents a] [subagents s])
       (record [sandbox sa] [commands co] [sessionController se] [profileContext pr] [workingDirectory wo] [llm ll]))
  (put events (record [event "system-prompt/assemble"] [handler (js "dsh/compare/payload.cjs" "listener" e "system-prompt/assemble")]))
  (put events (record [event "agent/pre-step"] [handler (js "dsh/compare/payload.cjs" "listener" e "agent/pre-step")]))
  (part start
    #:inject (tools)
    (put tools (record [name "agent_compare_start"]
                       [description "Build two to four independent versions of one task (a UI, a page, files or an answer) in isolated copies, run and serve each, and run the same bound checks on each. Use it when the user asks to compare versions or styles, or wants to try several approaches before choosing; do not use it for bug fixes or refactors with a single right answer. Returns immediately after admission with a runId; generation, verification and previews continue in the conversation A|B card while the main conversation remains available. The saved number of versions, styles, blind or open comparison, models and time budget are reused unless explicitly overridden. The user then tries every version, picks one, and reviews adoption. Use agent_compare_status for progress; do not start another comparison to poll. In a blind comparison, never claim which style or model produced which version before the user has chosen."]
                       [parameters (record [type "object"]
                                           [properties (record [task (record [type "string"]
                                                                           [description "The complete task, as the user stated it, plus every requirement and constraint. Every version receives exactly this text."])]
                                                              [time_limit_minutes (record [type "number"]
                                                                                         [description "Optional per-version generation budget, 5 to 120 minutes; defaults to the saved conversation setting."])]
                                                              [mode (record [type "string"]
                                                                           [description "Optional override; defaults to the saved comparison mode. Same-model gives each version a saved style; cross-model uses the saved model for each version."]
                                                                           [enum (list "same-model" "cross-model")])]
                                                              [versions (record [type "number"]
                                                                               [description "Optional number of versions, 2 to 4; defaults to the saved setting. More versions use more model usage."])])]
                                           [required (list "task")])]
                       [output (record [schema (record)]
                                       [render (js "dsh/compare/payload.cjs" "tool" e "agent_compare_start" "render")])]
                       [execute (js "dsh/compare/payload.cjs" "tool" e "agent_compare_start" "execute")])))
  (part status
    #:inject (tools)
    (put tools (record [name "agent_compare_status"]
                       [description "Report the state of an AgentCompare run (or the latest one for this main conversation): candidate stages, checks, adoption eligibility, the user's choice and adoption result. Reconcile interruption and owned previews when a previous host has exited. In a blind comparison, style and model names appear only after the user chose; an open comparison shows them throughout."]
                       [parameters (record [type "object"]
                                           [properties (record [run_id (record [type "string"]
                                                                             [description "Run id; omit for the latest run of this conversation."])])])]
                       [output (record [schema (record)]
                                       [render (js "dsh/compare/payload.cjs" "tool" e "agent_compare_status" "render")])]
                       [execute (js "dsh/compare/payload.cjs" "tool" e "agent_compare_status" "execute")])))
  (part ab
    #:inject (commands)
    (h <- resource "dsh/compare/sub.cjs" e "commands" (record [commands (list "ab")] [routes (list)]) (record))
    (put commands (record [name "ab"]
                          [description "A|B 对比：同一需求做 2–4 版，真跑、验收，盲选或公开对比，再采用到项目"]
                          [input (record [hint "写下需求；模型、时长和示例在输入框上方选择"])]
                          [handler (js "dsh/compare/payload.cjs" "command" h "ab")])))
  (part api
    #:inject (webServer connection)
    (c <- read connection)
    (h <- resource "dsh/compare/sub.cjs" e "webServer+connection"
         (record [commands (list)] [routes (list "/agent-compare/api")]) (record [connection c]))
    (put webServer (record [kind "prefix"] [path "/agent-compare/api"] [handler (js "dsh/compare/payload.cjs" "route" h "/agent-compare/api")]))))

;; dsh-onebot-qq 0.11.0 主条目. 桥在构造时存下 commands、agentDefaultModel、llm, 载荷给它转发对象; 另外两个在调用时取.
;; 各个键单独一块: llm 不在时 commands 照常可用 (手写的那一版缺一个就都取不到)
(define-plugin edsl-onebot-qq
  #:host dsh
  #:inject (pluginConfig agents sessions agentPresets sessionPersistence workspaceRegistry events)
  #:optional (loader)
  #:late (commands agentDefaultModel llm userQuestions sessionTitle)
  (cfg <- read pluginConfig)
  (a <- read agents)
  (s <- read sessions)
  (p <- read agentPresets)
  (sp <- read sessionPersistence)
  (w <- read workspaceRegistry)
  (ld <- read loader)
  (c <- read commands)
  (m <- read agentDefaultModel)
  (l <- read llm)
  (q <- read userQuestions)
  (t <- read sessionTitle)
  (e <- resource "dsh/onebot/root.cjs"
       (record [events (list "session/event" "session/flush")])
       (record [config cfg] [agents a] [sessions s] [agentPresets p] [sessionPersistence sp] [workspaceRegistry w]
               [loader ld])
       (record [commands c] [agentDefaultModel m] [llm l] [userQuestions q] [sessionTitle t]))
  (put events (record [event "session/event"] [handler (js "dsh/onebot/payload.cjs" "listener" e "session/event")]))
  (put events (record [event "session/flush"] [handler (js "dsh/onebot/payload.cjs" "listener" e "session/flush")])))

;; @michengai/dsh-skills-manager 1.5.0 宿主半侧. events 的发射器由外层直接读 (外层本来就依赖它); 调用期的五个服务各一块,
;; sessions 不在时另外四个照常可用 (手写的那一版 live 必需 sessions, 它不在就都取不到)
(define-template (skills-routes e ms (route ...))
  (put connection (record [path (literal-append "/api/michengai/dsh-skills-manager" route)] [methods ms] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" e (literal-append "/api/michengai/dsh-skills-manager" route))]))
  ...)

(define-plugin edsl-skills-manager
  #:host dsh
  #:inject (events)
  #:optional (agents)
  #:late (sessions workspaceRegistry agentPresets sandboxPolicy sessionProjections)
  (a <- read agents)
  (ev <- read events)
  (ss <- read sessions)
  (wr <- read workspaceRegistry)
  (ap <- read agentPresets)
  (sb <- read sandboxPolicy)
  (sp <- read sessionProjections)
  (e <- resource "dsh/skills/root.cjs"
       (record [tools (list "create_skill")]
               [events (list "agent-preset/selected" "agent/created" "agent/disposed" "tools/pre-execute")]
               [routes (list "/api/michengai/dsh-skills-manager/state" "/api/michengai/dsh-skills-manager/sidebar-entry"
                             "/api/michengai/dsh-skills-manager/workspaces" "/api/michengai/dsh-skills-manager/repositories"
                             "/api/michengai/dsh-skills-manager/clawhub/list"
                             "/api/michengai/dsh-skills-manager/clawhub/search"
                             "/api/michengai/dsh-skills-manager/skills-sh/search" "/api/michengai/dsh-skills-manager/browse"
                             "/api/michengai/dsh-skills-manager/repositories/refresh"
                             "/api/michengai/dsh-skills-manager/catalog/detail"
                             "/api/michengai/dsh-skills-manager/catalog/install"
                             "/api/michengai/dsh-skills-manager/repositories/add"
                             "/api/michengai/dsh-skills-manager/repositories/remove"
                             "/api/michengai/dsh-skills-manager/repositories/detail"
                             "/api/michengai/dsh-skills-manager/repositories/install"
                             "/api/michengai/dsh-skills-manager/repositories/installMany"
                             "/api/michengai/dsh-skills-manager/repositories/uninstall"
                             "/api/michengai/dsh-skills-manager/repositories/uninstallMany"
                             "/api/michengai/dsh-skills-manager/repositories/preview"
                             "/api/michengai/dsh-skills-manager/repositories/previewMany"
                             "/api/michengai/dsh-skills-manager/repositories/update"
                             "/api/michengai/dsh-skills-manager/repositories/updateMany"
                             "/api/michengai/dsh-skills-manager/repositories/rollback"
                             "/api/michengai/dsh-skills-manager/workspace-skills" "/api/michengai/dsh-skills-manager/enable"
                             "/api/michengai/dsh-skills-manager/disable" "/api/michengai/dsh-skills-manager/source-enable"
                             "/api/michengai/dsh-skills-manager/source-disable" "/api/michengai/dsh-skills-manager/root-path"
                             "/api/michengai/dsh-skills-manager/custom-source-add"
                             "/api/michengai/dsh-skills-manager/custom-source-update"
                             "/api/michengai/dsh-skills-manager/custom-source-remove"
                             "/api/michengai/dsh-skills-manager/custom-source-scan"
                             "/api/michengai/dsh-skills-manager/category-create"
                             "/api/michengai/dsh-skills-manager/category-rename"
                             "/api/michengai/dsh-skills-manager/category-delete"
                             "/api/michengai/dsh-skills-manager/category-assign"
                             "/api/michengai/dsh-skills-manager/category-move"
                             "/api/michengai/dsh-skills-manager/category-enable"
                             "/api/michengai/dsh-skills-manager/category-disable"
                             "/api/michengai/dsh-skills-manager/skill-note" "/api/michengai/dsh-skills-manager/delete"
                             "/api/michengai/dsh-skills-manager/trash-restore"
                             "/api/michengai/dsh-skills-manager/trash-delete" "/api/michengai/dsh-skills-manager/detail"
                             "/api/michengai/dsh-skills-manager/create" "/api/michengai/dsh-skills-manager/import"
                             "/api/michengai/dsh-skills-manager/upload")]
               [providers 1])
       (record [agents a])
       (record [sessions ss] [workspaceRegistry wr] [agentPresets ap] [sandboxPolicy sb] [sessionProjections sp])
       ev)
  (put events (record [event "agent-preset/selected"] [handler (js "dsh/skills/payload.cjs" "listener" e "agent-preset/selected")]))
  (put events (record [event "agent/created"] [handler (js "dsh/skills/payload.cjs" "listener" e "agent/created")]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/skills/payload.cjs" "listener" e "agent/disposed")]))
  (part tool
    #:inject (tools events)
    (put tools (record [name "create_skill"]
                       [description "Create a new local DSH skill in DSH_HOME/skills. Use only when the user explicitly asks to create or save a reusable skill."]
                       [parameters (record [type "object"]
                                           [properties (record [name (record [type "string"]
                                                                           [description "Skill name; it will be normalized to kebab-case."])]
                                                              [description (record [type "string"]
                                                                                  [description "A concise routing description for when to use the skill."])]
                                                              [body (record [type "string"]
                                                                           [description "Markdown instructions that form the skill body."])])]
                                           [required (list "name" "description" "body")]
                                           [additionalProperties #f])]
                       [output (record [schema (record [type "object"])]
                                       [render (js "dsh/skills/payload.cjs" "tool" e "create_skill" "render")])]
                       [execute (js "dsh/skills/payload.cjs" "tool" e "create_skill" "execute")]
                       [presentCall (js "dsh/skills/payload.cjs" "tool" e "create_skill" "presentCall")]))
    (put events (record [event "tools/pre-execute"] [handler (js "dsh/skills/payload.cjs" "listener" e "tools/pre-execute")])))
  (part provider
    #:inject (skills)
    (put skills (record [provider (js "dsh/skills/payload.cjs" "provider" e 0)])))
  (part routes
    #:inject (connection)
    (skills-routes e (list "GET" "HEAD") ("/state"))
    (skills-routes e (list "GET" "HEAD" "POST") ("/sidebar-entry"))
    (skills-routes e (list "GET" "HEAD") ("/workspaces" "/repositories"))
    (skills-routes e (list "GET") ("/clawhub/list" "/clawhub/search" "/skills-sh/search"))
    (skills-routes e (list "POST") ("/browse" "/repositories/refresh" "/catalog/detail" "/catalog/install" "/repositories/add"
      "/repositories/remove" "/repositories/detail" "/repositories/install" "/repositories/installMany"
      "/repositories/uninstall" "/repositories/uninstallMany" "/repositories/preview" "/repositories/previewMany"
      "/repositories/update" "/repositories/updateMany" "/repositories/rollback" "/workspace-skills" "/enable" "/disable"
      "/source-enable" "/source-disable" "/root-path" "/custom-source-add" "/custom-source-update" "/custom-source-remove"
      "/custom-source-scan" "/category-create" "/category-rename" "/category-delete" "/category-assign" "/category-move"
      "/category-enable" "/category-disable" "/skill-note" "/delete" "/trash-restore" "/trash-delete" "/detail" "/create"
      "/import" "/upload"))))
