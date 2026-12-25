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

  let plugins = [ tools_host; config; tagger ]
end
