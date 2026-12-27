(* 局部回卷 (edsl/FREER.md 21), 与 ../racket/rewind.rkt 是同一组. *)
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

  let tagger =
    plugin ~name:"tagger" ~inject:[ tools; Keys.config ] ~optional:[] ~provide:[] ~rewind:true
      (put tools (record [ ("name", str "tag"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "tag" ]) ])
         (read Keys.config (fun cfg ->
              when_ (field cfg "enabled")
                (put tools
                   (record [ ("name", field cfg "prefix"); ("public", bool true); ("prio", int 1);
                             ("exec", js "payload/echo.js" [ field cfg "prefix" ]) ])
                   done_)
              >> on "agent/created"
                   (fun ev -> put tools (record [ ("restrict", field ev "agent"); ("deny", str "rm") ]) done_)
                   (put tools (record [ ("name", str "tagged"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "tagged" ]) ])
                      done_)))
        : ([ `Tools | `Config ], _, _) prog)

  (* 提供东西的回卷插件 (Ext/Rewind.v 2026-12-27 起, rt.js 与 fork 都回卷): config 换了提供者时撤到读 config 之前;
     回卷不留提供 x: 先等依赖者 x-user 卸载, 才撤 xm-done 与 x; xm 留着 *)
  let x_maker =
    plugin ~name:"x-maker" ~inject:[ tools; Keys.config ] ~optional:[] ~provide:[] ~export:[ (Keys.x, 0) ] ~rewind:true
      (put tools (record [ ("name", str "xm"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "xm" ]) ])
         (read Keys.config (fun cfg ->
              provide Keys.x (record [ ("kind", field cfg "prefix") ])
                (put tools
                   (record [ ("name", str "xm-done"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "xm-done" ]) ])
                   done_)))
        : ([ `Tools | `Config ], _, [ `X ]) prog)

  let x_user =
    plugin ~name:"x-user" ~inject:[ tools; Keys.x ] ~optional:[] ~provide:[]
      (read Keys.x (fun xv ->
           put tools
             (record [ ("name", str "xu"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ field xv "kind" ]) ])
             done_)
        : ([ `Tools | `X ], _, _) prog)

  (* spawn 过的回卷插件 (Ext/Rewind.v 2026-12-27 的 es_retire, rt.js 与 fork 都回卷): config 换了提供者时撤到读 config 之前;
     回卷不留子 fiber: 先处置 s-kid、等它移除, 才撤 spawn 项; sm 留着 *)
  let s_kid =
    plugin ~name:"s-kid" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools (record [ ("name", str "sk"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "sk" ]) ]) done_
        : ([ `Tools ], _, _) prog)

  let s_maker =
    plugin ~name:"s-maker" ~inject:[ tools; Keys.config ] ~optional:[] ~provide:[] ~rewind:true
      (put tools (record [ ("name", str "sm"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "sm" ]) ])
         (read Keys.config (fun cfg ->
              spawn s_kid
                (put tools
                   (record [ ("name", str "sm-done"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ field cfg "prefix" ]) ])
                   done_)))
        : ([ `Tools | `Config ], _, _) prog)

  let plugins = [ tools_host; config; tagger; x_maker; x_user; s_kid; s_maker ]
end
