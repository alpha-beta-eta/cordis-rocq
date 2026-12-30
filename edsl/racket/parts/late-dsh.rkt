#lang s-exp "../lang.rkt"
;; 用 #:late 改写的两个插件 (edsl/PARTS.md 第 4 节): 不再有手写的 live 子插件, 也不用载荷 part.cjs. 来历与其余注释见 ../dsh.rkt.
;; test/compare.mjs 设 COMPARE_PARTS=late、test/onebot.mjs 设 OB_LATE=1 时跑这一版.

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
