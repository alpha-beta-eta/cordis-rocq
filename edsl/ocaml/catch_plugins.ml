(* 局部 catch (edsl/FREER.md 22)、有界循环 (第 24 节)、fiber 内的并发 (第 25 节) 与加载中途等待 (第 26 节), 与 ../racket/catch.rkt 是同一组. *)
open Keys

module Make (S : Sym.S) = struct
  open S
  open Sym.Sugar (S)

  let tools_host =
    plugin ~name:"tools-host" ~inject:[] ~optional:[] ~provide:[] ~export:[ (tools, 0) ]
      (provide tools (record [ ("kind", str "tools") ]) done_ : ([ `Tools ], _, [ `Tools ]) prog)

  let config =
    plugin ~name:"config" ~inject:[] ~optional:[] ~provide:[] ~export:[ (config, 0) ]
      (provide config (record [ ("enabled", bool false); ("prefix", str "pet"); ("names", list [ str "ls"; str "cat" ]) ]) done_
        : ([ `Config ], _, [ `Config ]) prog)

  let tool name = record [ ("name", str name); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str name ]) ]

  let namer =
    plugin ~name:"namer" ~inject:[ tools; Keys.config ] ~optional:[] ~provide:[] ~freer:true
      (put tools (tool "base")
         (read Keys.config (fun cfg ->
              try_
                (put tools
                   (record [ ("name", field cfg "prefix"); ("public", bool true); ("prio", int 1);
                             ("exec", js "payload/echo.js" [ field cfg "prefix" ]) ])
                   (when_ (not_ (field cfg "enabled")) (fail "disabled")))
                (put tools
                   (record [ ("name", str "plain"); ("public", bool true); ("prio", int 1); ("exec", js "payload/echo.js" [ str "plain" ]) ])
                   done_)
              >> put tools (tool "tail") done_))
        : ([ `Tools | `Config ], _, _) prog)

  let nested =
    plugin ~name:"nested" ~inject:[ tools ] ~optional:[] ~provide:[] ~freer:true
      (try_
         (put tools (tool "a") (try_ (put tools (tool "b") (fail "b")) (fail "inner")))
         (put tools (tool "c") done_)
        : ([ `Tools ], _, _) prog)

  let lister =
    plugin ~name:"lister" ~inject:[ tools; Keys.config ] ~optional:[] ~provide:[] ~freer:true
      (read Keys.config (fun cfg ->
           try_
             (loop ~max:4 (field cfg "names") (fun n ->
                  put tools (record [ ("name", n); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ n ]) ]) done_))
             (put tools (tool "none") done_)
           >> put tools (tool "listed") done_)
        : ([ `Tools | `Config ], _, _) prog)

  let plain_lister =
    plugin ~name:"plain-lister" ~inject:[ tools; Keys.config ] ~optional:[] ~provide:[]
      (read Keys.config (fun cfg ->
           loop ~max:4 (field cfg "names") (fun n ->
               when_ (not_ (eq n (str "cat")))
                 (put tools (record [ ("name", str "plain-x"); ("public", bool false); ("prio", int 0); ("exec", js "payload/echo.js" [ n ]) ]) done_))
           >> put tools (tool "plain-done") done_)
        : ([ `Tools | `Config ], _, _) prog)

  let gatherer =
    plugin ~name:"gatherer" ~inject:[ tools ] ~optional:[] ~provide:[] ~freer:true
      (par
         [ ext (record [ ("ask", str "left") ]) (fun a ->
               put tools (record [ ("name", str "left"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ a ]) ]) done_);
           ext (record [ ("ask", str "right") ]) (fun b ->
               put tools (record [ ("name", str "right"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ b ]) ]) done_) ]
       >> put tools (tool "gathered") done_
        : ([ `Tools ], _, _) prog)

  let par_provider =
    plugin ~name:"par-provider" ~inject:[ tools ] ~optional:[] ~provide:[] ~freer:true ~export:[ (Keys.api, 0) ]
      (par
         [ ext (record [ ("ask", str "p-left") ]) (fun a ->
               put tools (record [ ("name", str "p-left"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ a ]) ]) done_);
           ext (record [ ("ask", str "p-right") ]) (fun b ->
               put tools (record [ ("name", str "p-right"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ b ]) ]) done_) ]
       >> provide Keys.api (record [ ("kind", str "api") ]) done_
        : ([ `Tools ], _, [ `Api ]) prog)

  let par_reactor =
    plugin ~name:"par-reactor" ~inject:[ tools ] ~optional:[] ~provide:[] ~freer:true
      (on "agent/created"
         (fun ev ->
           par
             [ put tools (record [ ("restrict", field ev "agent"); ("deny", str "rm") ]) done_;
               put tools (record [ ("restrict", field ev "agent"); ("deny", str "ls") ]) done_ ])
         done_
        : ([ `Tools ], _, _) prog)

  let late_namer =
    plugin ~name:"late-namer" ~inject:[ tools ] ~optional:[ Keys.config ] ~provide:[] ~freer:true
      (put tools (tool "early")
         (await Keys.config (fun cfg ->
              put tools
                (record [ ("name", field cfg "prefix"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ field cfg "prefix" ]) ])
                done_))
        : ([ `Tools ], [ `Config ], _) prog)

  (* 提供者里的 try (Ext/Catch.v 2026-12-27 起演算允许, rt.js 与 fork 都接); 走完才提供 x *)
  let try_provider =
    plugin ~name:"try-provider" ~inject:[ tools; Keys.config ] ~optional:[] ~provide:[] ~freer:true ~export:[ (Keys.x, 0) ]
      (read Keys.config (fun cfg ->
           try_
             (put tools (tool "tp-body") (when_ (not_ (field cfg "enabled")) (fail "disabled")))
             (put tools (tool "tp-plain") done_)
           >> provide Keys.x (record [ ("kind", str "x") ]) done_)
        : ([ `Tools | `Config ], _, [ `X ]) prog)

  (* 反应里的 try: 反应子 fiber 自己接住 *)
  let try_reactor =
    plugin ~name:"try-reactor" ~inject:[ tools ] ~optional:[] ~provide:[] ~freer:true
      (on "agent/created"
         (fun ev ->
           try_
             (put tools (record [ ("restrict", field ev "agent"); ("deny", str "rm") ]) (fail "x"))
             (put tools (record [ ("restrict", field ev "agent"); ("deny", str "ls") ]) done_))
         done_
        : ([ `Tools ], _, _) prog)

  let plugins =
    [ tools_host; config; namer; nested; lister; plain_lister; gatherer; par_provider; par_reactor; late_namer; try_provider; try_reactor ]
end
