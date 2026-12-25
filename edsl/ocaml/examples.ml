(* 示例插件, 与 ../racket/examples.rkt 是同一组. 每个插件把它的键集标注成闭的变体:
   ([可访问的键], [可选依赖], [可提供的键]) prog; 用到别的键是类型错误. *)
open Keys

module Make (S : Sym.S) = struct
  open S
  open Sym.Sugar (S)

  let tools_host =
    plugin ~name:"tools-host" ~inject:[] ~optional:[] ~provide:[] ~export:[ (tools, 0) ]
      (provide tools (record [ ("kind", str "tools") ]) done_ : ([ `Tools ], _, [ `Tools ]) prog)

  let config =
    plugin ~name:"config" ~inject:[] ~optional:[] ~provide:[] ~export:[ (config, 0) ]
      (provide config (record [ ("enabled", bool true); ("prefix", str "pet") ]) done_
        : ([ `Config ], _, [ `Config ]) prog)

  let shell =
    plugin ~name:"shell" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools (record [ ("name", str "ls"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "ls" ]) ])
         (put tools (record [ ("name", str "cat"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "cat" ]) ])
            done_)
        : ([ `Tools ], _, _) prog)

  let alias =
    plugin ~name:"alias" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools (record [ ("name", str "dir"); ("public", bool true); ("prio", int 0); ("alias", str "ls"); ("when", str "ls") ]) done_
        : ([ `Tools ], _, _) prog)

  let pet_helper =
    plugin ~name:"pet-helper" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools
         (record [ ("name", str "pet-help"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "pet-help" ]) ])
         done_
        : ([ `Tools ], _, _) prog)

  let pet =
    plugin ~name:"pet" ~inject:[ tools ] ~optional:[ Keys.config ] ~provide:[]
      (read_opt Keys.config (fun cfg ->
           when_ (present cfg)
             (when_ (field cfg "enabled")
                (put tools
                   (record [ ("name", field cfg "prefix"); ("public", bool true); ("prio", int 1);
                             ("exec", js "payload/echo.js" [ field cfg "prefix" ]) ])
                   done_))
           >> resource "payload/timer.js" [ str "pet" ] (fun _ ->
                on "agent/created"
                   (fun ev -> put tools (record [ ("restrict", field ev "agent"); ("deny", str "rm") ]) done_)
                   (spawn pet_helper done_)))
        : ([ `Tools ], [ `Config ], _) prog)

  let ticker =
    plugin ~name:"ticker" ~inject:[ tools ] ~optional:[] ~provide:[]
      (interval (int 1000) (js "payload/tick.js" [ str "beat" ]) (fun _ ->
           timeout (int 50) (js "payload/tick.js" [ str "once" ]) (fun _ ->
               put tools (record [ ("name", str "ticker"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "ticker" ]) ])
                 done_))
        : ([ `Tools ], _, _) prog)

  let daemon =
    plugin ~name:"daemon" ~inject:[ tools ] ~optional:[] ~provide:[]
      (process (str "node")
         (list [ str "-e"; str "process.stdout.write(String(process.env.EDSL_TAG));process.stdin.pipe(process.stdout)" ])
         ~opts:(record [ ("env", record [ ("EDSL_TAG", str "daemon:") ]) ])
         (fun p ->
           put tools (record [ ("name", str "daemon"); ("public", bool true); ("prio", int 0); ("exec", js "payload/pipe.js" [ p ]) ]) done_)
        : ([ `Tools ], _, _) prog)

  let runner =
    plugin ~name:"runner" ~inject:[ tools ] ~optional:[] ~provide:[]
      (calls (fun c ->
           put tools (record [ ("name", str "run"); ("public", bool true); ("prio", int 0); ("exec", js "payload/run.js" [ c ]) ]) done_)
        : ([ `Tools ], _, _) prog)

  let web =
    plugin ~name:"web" ~inject:[ tools ] ~optional:[] ~provide:[]
      (listen (int 0) (js "payload/hello.js" [ str "hello" ]) (fun s ->
           put tools (record [ ("name", str "web"); ("public", bool true); ("prio", int 0); ("exec", js "payload/url.js" [ s ]) ]) done_)
        : ([ `Tools ], _, _) prog)

  let link =
    plugin ~name:"link" ~inject:[ tools ] ~optional:[] ~provide:[]
      (connect (str "ws://127.0.0.1:18644/edsl") (fun w ->
           put tools (record [ ("name", str "link"); ("public", bool true); ("prio", int 0); ("exec", js "payload/wsend.js" [ w ]) ]) done_)
        : ([ `Tools ], _, _) prog)

  let watcher =
    plugin ~name:"watcher" ~inject:[ tools ] ~optional:[] ~provide:[]
      (watch (str "/tmp/edsl-watch") (js "payload/seen.js" [ str "watcher" ])
         ~opts:(record [ ("recursive", bool true) ])
         (fun _ ->
           put tools (record [ ("name", str "watched"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "watched" ]) ])
             done_)
        : ([ `Tools ], _, _) prog)

  let pool =
    plugin ~name:"pool" ~inject:[ tools ] ~optional:[] ~provide:[]
      (worker (str "payload/square.js") ~opts:(record [ ("data", record [ ("factor", int 3) ]) ]) (fun w ->
           put tools (record [ ("name", str "square"); ("public", bool true); ("prio", int 0); ("exec", js "payload/ask.js" [ w ]) ]) done_)
        : ([ `Tools ], _, _) prog)

  (* 裸 TCP 服务器、后端挂了即失败、出站连接带重连策略 (edsl/PROTOTYPE.md 10.56, 与 examples.rkt 相同) *)
  let echo =
    plugin ~name:"echo" ~inject:[ tools ] ~optional:[] ~provide:[]
      (tcp (int 0) (js "payload/echo-tcp.js" [ str "echo" ]) (fun s ->
           put tools (record [ ("name", str "echo"); ("public", bool true); ("prio", int 0); ("exec", js "payload/addr.js" [ s ]) ]) done_)
        : ([ `Tools ], _, _) prog)

  let backend =
    plugin ~name:"backend" ~inject:[ tools ] ~optional:[] ~provide:[]
      (process (str "node") (list [ str "-e"; str "process.stdin.resume()" ]) ~opts:(record [ ("crash", bool true) ]) (fun p ->
           put tools (record [ ("name", str "backend"); ("public", bool true); ("prio", int 0); ("exec", js "payload/pid.js" [ p ]) ]) done_)
        : ([ `Tools ], _, _) prog)

  (* 持续的外部读取 (edsl/PROTOTYPE.md 10.58, 与 examples.rkt 相同) *)
  let lister =
    plugin ~name:"lister" ~inject:[ tools ] ~optional:[] ~provide:[]
      (observe (record [ ("kind", str "tools"); ("prefix", str "mcp__") ]) (fun ts ->
           put tools (record [ ("name", str "lister"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ ts ]) ]) done_)
        : ([ `Tools ], _, _) prog)

  let relink =
    plugin ~name:"relink" ~inject:[ tools ] ~optional:[] ~provide:[]
      (connect (str "ws://127.0.0.1:18644/edsl")
         ~opts:(record [ ("reconnect", record [ ("delay", int 50); ("tries", int 3) ]); ("crash", bool true) ])
         (fun w ->
           put tools (record [ ("name", str "relink"); ("public", bool true); ("prio", int 0); ("exec", js "payload/wsend.js" [ w ]) ]) done_)
        : ([ `Tools ], _, _) prog)

  (* 键卫生: 私有名与私有依赖, 导出名的优先级 (与 examples.rkt 相同) *)
  let vault_reader =
    plugin ~name:"vault-reader" ~inject:[] ~local:[ secret ] ~optional:[] ~provide:[]
      (read secret (fun s -> put secret (record [ ("reader", field s "kind") ]) done_) : ([ `Secret ], _, _) prog)

  let vault =
    plugin ~name:"vault" ~inject:[] ~optional:[] ~provide:[ secret ]
      (provide secret (record [ ("kind", str "vault") ]) (spawn vault_reader done_) : ([ `Secret ], _, [ `Secret ]) prog)

  let tools_mirror =
    plugin ~name:"tools-mirror" ~inject:[] ~optional:[] ~provide:[] ~export:[ (tools, 1) ]
      (provide tools (record [ ("kind", str "mirror") ]) done_ : ([ `Tools ], _, [ `Tools ]) prog)

  let greeter =
    plugin ~name:"greeter" ~inject:[ tools ] ~optional:[] ~provide:[]
      (ext (record [ ("kind", str "setting"); ("key", str "greeting") ]) (fun g ->
           if_ (eq (field g "mode") (str "loud"))
             (put tools (record [ ("name", str "greet"); ("public", bool true); ("prio", int 0);
                                  ("exec", js "payload/echo.js" [ str "HELLO" ]) ]) done_)
             (put tools (record [ ("name", str "greet"); ("public", bool true); ("prio", int 0);
                                  ("exec", js "payload/echo.js" [ str "hello" ]) ]) done_))
        : ([ `Tools ], _, _) prog)

  let shell_plus =
    plugin ~name:"shell-plus" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools (record [ ("name", str "ls"); ("public", bool true); ("prio", int 5); ("exec", js "payload/echo.js" [ str "ls --color" ]) ])
         done_
        : ([ `Tools ], _, _) prog)

  let door =
    plugin ~name:"door" ~inject:[] ~optional:[] ~provide:[]
      (on "agent/created" (fun ev -> emit "door/open" (record [ ("agent", field ev "agent") ]) done_) done_
        : (_, _, _) prog)

  let bell =
    plugin ~name:"bell" ~inject:[ tools ] ~optional:[] ~provide:[]
      (on "door/open"
         (fun ev ->
           put tools (record [ ("name", field ev "agent"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "ding" ]) ]) done_)
         done_
        : ([ `Tools ], _, _) prog)

  let counter_view =
    plugin ~name:"counter-view" ~inject:[ tools ] ~optional:[] ~provide:[] ~data:Sym.Data.Inherit
      (data (fun d ->
           put tools (record [ ("name", field d "label"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "count" ]) ]) done_)
        : ([ `Tools ], _, _) prog)

  let counter =
    plugin ~name:"counter" ~inject:[ tools ] ~optional:[] ~provide:[]
      ~data:(Sym.Data.Fields [ ("count", Sym.Data.Int 0); ("label", Sym.Data.Str "count"); ("tags", Sym.Data.Strs [ "demo" ]) ])
      (spawn counter_view (on "count/bump" (fun ev -> update_data [ ("count", field ev "n") ] done_) done_)
        : ([ `Tools ], _, _) prog)

  (* 客户端 (edsl/PROTOTYPE.md 10.60, 同 Racket 版): 工具栏上的徽标, 全局 keydown, #log 下的变动 *)
  let badge =
    let p = "payload/dom.js" in
    plugin ~name:"badge" ~inject:[] ~optional:[] ~provide:[]
      (dom_node (str "#toolbar") (str "span")
         ~opts:(record [ ("attrs", record [ ("class", str "edsl-badge"); ("data-count", str "0") ]); ("text", str "-") ])
         (fun n ->
           dom_listen (str "window") (str "keydown") (js p [ str "key"; n ]) ~opts:(record [ ("passive", bool true) ]) (fun _ ->
               dom_watch (str "#log") (js p [ str "count"; n ]) ~opts:(record [ ("childList", bool true); ("subtree", bool true) ])
                 (fun _ -> done_)))
        : (_, _, _) prog)

  let plugins = [ tools_host; config; shell; alias; pet_helper; pet; ticker; daemon; runner; web; link; watcher; pool; echo; backend; lister; relink; vault_reader; vault; tools_mirror; greeter; shell_plus; door; bell; counter_view; counter; badge ]
end
