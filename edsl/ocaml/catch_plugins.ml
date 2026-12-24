(* 局部 catch (edsl/EDSL.md 22), 与 ../racket/catch.rkt 是同一组. *)
open Keys

module Make (S : Sym.S) = struct
  open S
  open Sym.Sugar (S)

  let tools_host =
    plugin ~name:"tools-host" ~inject:[] ~optional:[] ~provide:[] ~export:[ (tools, 0) ]
      (provide tools (record [ ("kind", str "tools") ]) done_ : ([ `Tools ], _, [ `Tools ]) prog)

  let config =
    plugin ~name:"config" ~inject:[] ~optional:[] ~provide:[] ~export:[ (config, 0) ]
      (provide config (record [ ("enabled", bool false); ("prefix", str "pet") ]) done_
        : ([ `Config ], _, [ `Config ]) prog)

  let tool name = record [ ("name", str name); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str name ]) ]

  let namer =
    plugin ~name:"namer" ~inject:[ tools; Keys.config ] ~optional:[] ~provide:[]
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
    plugin ~name:"nested" ~inject:[ tools ] ~optional:[] ~provide:[]
      (try_
         (put tools (tool "a") (try_ (put tools (tool "b") (fail "b")) (fail "inner")))
         (put tools (tool "c") done_)
        : ([ `Tools ], _, _) prog)

  let plugins = [ tools_host; config; namer; nested ]
end
