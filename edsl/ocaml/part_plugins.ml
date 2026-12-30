(* part_plugins.ml —— 依赖块 part 与调用期读取 read_late (blocks.ml, edsl/PARTS.md) 的正例, 与 ../racket/parts/{with,late}.rkt
   是同样的插件; check.sh 比较两版的输出. *)
open Sym

module With (S0 : Sym.S) = struct
  module S = Blocks.Make (S0)
  open S
  open Sym.Sugar (S)
  module D = Dsh.Make (S)
  let empty = record []
  let p =
    plugin ~name:"p" ~inject:[ Keys.config ] ~ports:[ Port.decl Dsh.agents; Port.decl Dsh.events ] ~optional:[]
      ~optional_ports:[ Port.decl Dsh.sessions ] ~provide:[ Keys.api ]
      (read_port Dsh.agents (fun a ->
       read Keys.config (fun cfg ->
       resource "x.cjs" [ record [ ("agents", a) ] ] (fun e ->
       provide Keys.api (record [ ("engine", e) ])
       (* 捕获句柄; 同一个变量用两次只有一个字段 *)
       (part ~name:"tool" ~env:[ ("e", e) ] ~ports:[ Port.decl Dsh.tools ]
          (put_port Dsh.tools
             (D.tool ~name:(str "t") ~description:(str "d") ~parameters:empty
                ~output:(record [ ("schema", empty); ("render", js "p.cjs" [ str "r"; e ]) ])
                ~execute:(js "p.cjs" [ str "x"; e ]) ())
             done_ : ([ `Tools ], _, _) prog)
       (* 什么都不捕获: 没有环境键 *)
       (part ~name:"plain" ~ports:[ Port.decl Dsh.commands ]
          (put_port Dsh.commands
             (D.command ~name:(str "c") ~description:(str "d") ~handler:(js "p.cjs" [ str "h" ]) ())
             done_ : ([ `Commands ], _, _) prog)
       (* 写在分支里: 没走到的路径上补空的环境; 块里可以有反应 *)
       (if_ (field cfg "web")
          (part ~name:"web" ~env:[ ("e", e); ("cfg", cfg) ] ~ports:[ Port.decl Dsh.webServer ]
             ~optional_ports:[ Port.decl Dsh.sessions ]
             (read_port_opt Dsh.sessions (fun s ->
              resource "y.cjs" [ e; s ] (fun h ->
              put_port Dsh.webServer (D.route ~kind:(str "exact") ~path:(str "/p") ~handler:(js "p.cjs" [ str "route"; h ]) ())
              (on "x/y" (fun ev -> resource "z.cjs" [ ev; e; cfg ] (fun _ -> done_))
              done_)))
              : ([ `WebServer ], [ `Sessions ], _) prog)
           done_)
          (when_ (field cfg "other")
             (part ~name:"other" ~env:[ ("cfg", cfg) ]
                (resource "o.cjs" [ field cfg "other" ] (fun _ -> done_))
              done_))
        >>
       (* 嵌套: 里层用到最外层的 e 与中间层的 h, e 经中间的块逐层传下去 *)
       (part ~name:"mid" ~ports:[ Port.decl Dsh.webServer ]
          (resource "m.cjs" [] (fun h ->
           part ~name:"inner" ~env:[ ("e", e); ("h", h) ] ~optional_ports:[ Port.decl Dsh.webServer ]
             (read_port_opt Dsh.webServer_view (fun w ->
              when_ (present w) (resource "i.cjs" [ e; h; w ] (fun _ -> done_)))
              : (_, [ `WebServer ], _) prog)
           done_))
       (put_port Dsh.events (D.listener ~event:(str "x") ~handler:(js "p.cjs" [ str "l"; e ]))
       done_))))))))
       : ([ `Agents | `Config | `Events | `Api ], [ `Sessions ], [ `Api | `Part ]) prog)
  let plugins = complete [ p ]
end

module Late (S0 : Sym.S) = struct
  module S = Blocks.Make (S0)
  open S
  module D = Dsh.Make (S)
  let caller =
    plugin ~name:"caller" ~host:Dsh.host ~inject:[ Keys.config ] ~optional:[] ~provide:[]
      (read Keys.config (fun _ ->
       read_late ~name:"l" Dsh.llm (fun l ->
       read_late ~name:"c" Dsh.commands_view (fun c ->
       (* 获取时就去取: 一律取不到 *)
       resource "payload/late.cjs" [ str "outer"; record [ ("llm", l); ("commands", list [ c ]) ] ] (fun e ->
       (* 块捕获引用: 用的是归这一块的视图 *)
       part ~name:"tool" ~env:[ ("e", e) ] ~ports:[ Port.decl Dsh.tools ]
         (resource "payload/late.cjs" [ str "tool"; record [ ("llm", l) ]; e ] (fun h ->
          put_port Dsh.tools
            (D.tool ~name:(str "t") ~description:(str "d") ~parameters:(record [])
               ~output:(record [ ("schema", record []); ("render", js "payload/latecall.js" []) ])
               ~execute:(js "payload/latecall.js" [ l; h ]) ())
          done_)
          : ([ `Tools ], _, _) prog)
       (* 块自己的 read_late *)
       (part ~name:"own"
         (read_late ~name:"m" Dsh.llm (fun m ->
          resource "payload/late.cjs" [ str "own"; record [ ("llm", m) ] ] (fun _ -> done_)))
       done_)))))
       : ([ `Config ], _, [ `Part ]) prog)
  let plugins = complete [ caller ]
end
