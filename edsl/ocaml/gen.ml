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

(* 整组插件先经 blocks.ml 物化再解释回去, 输出应当不变 (示例集名 via:<集>, 输出文件名不带 via:) *)
module Via (M : SET) (S0 : Sym.S) = struct
  module S = Blocks.Make (S0)
  module P = M (S)
  let plugins = S.complete P.plugins
end

let () =
  let set = Sys.argv.(1) and out = Sys.argv.(2) in
  let platform = if Array.length Sys.argv > 3 then Some Sys.argv.(3) else None in
  Option.iter (fun p -> Sym.platform := p) platform;
  let via, set =
    match String.split_on_char ':' set with [ "via"; s ] -> (true, s) | _ -> (false, set) in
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
    | "catch" -> (module Catch_plugins.Make)
    | "with" -> (module Part_plugins.With)
    | "late" -> (module Part_plugins.Late)
    | "loop-provide" -> (module Negative.Loop_provide)
    | "par-try" -> (module Negative.Par_try)
    | "par-await" -> (module Negative.Par_await)
    | "live-self" -> (module Negative.Live_self)
    | "freer-undeclared" -> (module Negative.Freer_undeclared)
    | "blocks" -> List.iter print_endline Negative.Blocks_bad.cases; exit 0
    | s ->
      (match String.split_on_char ':' s with
       | [ "block"; case ] -> (module Negative.Blocks_bad.Make (struct let case = case end))
       | _ -> failwith ("unknown set " ^ s))
  in
  let m : (module SET) = if via then (let module M = (val m) in (module Via (M))) else m in
  run m (match platform with Some p -> set ^ "." ^ p | None -> set) out
