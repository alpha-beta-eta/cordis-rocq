(* gen.exe <示例集> <输出目录> [平台]: 对一组插件运行三个解释, 写出 <示例集>.{ast,analysis,js}.
   给了平台时按它生成, 文件名是 <示例集>.<平台>.*; 不给时按 linux 生成 (edsl/PROTOTYPE.md 10.28).
   分析出错时不生成 JS, 退出码为 1. *)
open Interp

module type SET = functor (S : Sym.S) -> sig val plugins : S.plugin list end

let run (module M : SET) base out =
  let module A = M (Ast) in
  let module J = M (Js) in
  let module N = M (Ana) in
  let write ext s =
    let oc = open_out_bin (Filename.concat out (base ^ ext)) in
    output_string oc s; close_out oc
  in
  let results = List.map Ana.analyze N.plugins in
  let link = Ana.link_check N.plugins in
  let analysis = String.concat "\n" (List.map (fun (l, _, _) -> l) results @ link) ^ "\n" in
  write ".analysis" analysis;
  write ".ast" (String.concat "\n" (List.map Ast.render A.plugins) ^ "\n");
  print_string analysis;
  let bad = List.exists (fun (_, e, _) -> e <> []) results
            || List.exists (fun l -> List.exists (fun pre -> String.length l >= String.length pre && String.sub l 0 (String.length pre) = pre) [ "cycle:"; "local "; "ksub "; "spawn " ]) link in
  if bad then (prerr_endline "分析未通过, 不生成 JS"; exit 1)
  else write ".js" (Js.render_module J.plugins)

let () =
  let set = Sys.argv.(1) and out = Sys.argv.(2) in
  let platform = if Array.length Sys.argv > 3 then Some Sys.argv.(3) else None in
  Option.iter (fun p -> Sym.platform := p) platform;
  let m : (module SET) =
    match set with
    | "examples" -> (module Examples.Make)
    | "partial" -> (module Negative.Partial)
    | "early" -> (module Negative.Early)
    | "opt-put" -> (module Negative.Opt_put)
    | "cycle" -> (module Negative.Cycle)
    | "local-root" -> (module Negative.Local_root)
    | "ksub" -> (module Negative.Ksub)
    | "contrib-tag" -> (module Negative.Contrib_tag)
    | "contrib-prio" -> (module Negative.Contrib_prio)
    | "platform-absent" -> (module Negative.Platform_absent)
    | "dsh" -> (module Dsh_plugins.Make)
    | "layers" -> (module Layer_plugins.Make)
    | "guards" -> (module Guards.Make)
    | "rewind" -> (module Rewind_plugins.Make)
    | "rewind-provide" -> (module Negative.Rewind_provide)
    | "catch" -> (module Catch_plugins.Make)
    | "try-provide" -> (module Negative.Try_provide)
    | "try-react" -> (module Negative.Try_react)
    | "loop-provide" -> (module Negative.Loop_provide)
    | "par-try" -> (module Negative.Par_try)
    | "par-await" -> (module Negative.Par_await)
    | "freer-undeclared" -> (module Negative.Freer_undeclared)
    | s -> failwith ("unknown set " ^ s)
  in
  run m (match platform with Some p -> set ^ "." ^ p | None -> set) out
