(* 带谓词的贡献与经过否定的环 (edsl/PROTOTYPE.md 10.33, 10.51, 10.52), 与 ../racket/guards.rkt 是同一组. *)
open Keys

module Make (S : Sym.S) = struct
  open S

  let pub = ("public", bool true)

  let tools_host =
    plugin ~name:"tools-host" ~inject:[] ~optional:[] ~provide:[] ~export:[ (tools, 0) ]
      (provide tools (record [ ("kind", str "tools") ]) done_ : ([ `Tools ], _, [ `Tools ]) prog)

  (* 分层的否定: 没有 exa 时 ls 用 plain. 不报. *)
  let exa =
    plugin ~name:"exa" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools (record [ ("name", str "exa"); pub ]) done_ : ([ `Tools ], _, _) prog)

  let plain =
    plugin ~name:"plain" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools (record [ ("name", str "ls"); pub; ("when", record [ ("not", str "exa") ]) ]) done_ : ([ `Tools ], _, _) prog)

  (* 只有正条件的环: 取最小不动点, 不报. *)
  let ring =
    plugin ~name:"ring" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools (record [ ("name", str "p"); pub; ("when", str "q") ])
         (put tools (record [ ("name", str "q"); pub; ("when", record [ ("has", str "p") ]) ]) done_)
        : ([ `Tools ], _, _) prog)

  (* 经过否定的环: x 要没有 y, y 要有 w 且没有 x. 依赖 x 的 z 也读作 unstratified. *)
  let left =
    plugin ~name:"left" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools (record [ ("name", str "x"); pub; ("when", record [ ("not", str "y") ]) ]) done_ : ([ `Tools ], _, _) prog)

  let right =
    plugin ~name:"right" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools
         (record [ ("name", str "y"); pub; ("when", record [ ("all", list [ str "w"; record [ ("not", str "x") ] ]) ]) ])
         done_
        : ([ `Tools ], _, _) prog)

  let follower =
    plugin ~name:"follower" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools (record [ ("name", str "z"); pub; ("when", record [ ("any", list [ str "x"; str "ls" ]) ]) ]) done_
        : ([ `Tools ], _, _) prog)

  (* 私有名的环: 私有名的守卫只看本插件的贡献, 节点带插件名. *)
  let solo =
    let not_private n = record [ ("not", record [ ("has", str n); ("public", bool false) ]) ] in
    plugin ~name:"solo" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools (record [ ("name", str "m"); ("when", not_private "n") ])
         (put tools (record [ ("name", str "n"); ("when", not_private "m") ]) done_)
        : ([ `Tools ], _, _) prog)

  (* 私有名的条件提到公开名 exa: 报 guard-public. s 的条件只提私有名, 不报. *)
  let peek =
    plugin ~name:"peek" ~inject:[ tools ] ~optional:[] ~provide:[]
      (put tools (record [ ("name", str "r"); ("when", str "exa") ])
         (put tools (record [ ("name", str "s"); ("when", record [ ("has", str "r"); ("public", bool false) ]) ]) done_)
        : ([ `Tools ], _, _) prog)

  (* 守卫不是字面量: 分析器不看它. *)
  let opaque =
    plugin ~name:"opaque" ~inject:[ tools ] ~optional:[ Keys.config ] ~provide:[]
      (read_opt Keys.config (fun c -> put tools (record [ ("name", str "v"); pub; ("when", field c "guard") ]) done_)
        : ([ `Tools | `Config ], _, _) prog)

  let plugins = [ tools_host; exa; plain; ring; left; right; follower; solo; peek; opaque ]
end
