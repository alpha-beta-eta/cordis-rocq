(* 原语的参数是类型的一部分: interval 少给了毫秒数, 类型检查报错 *)
open Keys

module Make (S : Sym.S) = struct
  open S

  let beat =
    plugin ~name:"beat" ~inject:[ tools ] ~optional:[] ~provide:[]
      (interval (js "payload/tick.js" [ str "beat" ]) (fun _ -> done_) : ([ `Tools ], _, _) prog)
end
