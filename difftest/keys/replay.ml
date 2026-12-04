(* Replay rt.js runs in hygienic-keys mode on the extracted kstep of keys/theories/Scoped.v,
   one label per rt step.

   Usage: replay <trace.txt>   (the output of keys/run.mjs)

   The mapping is the one of ../rt/replay.ml, with [kstep] in place of the core step:

     insert i c     X-Insert c (refused when c's instance id is taken)   refuse c   X-Insert c disabled
     dispose i 1    ODispose n           restart i 1   ORestart n          restart i 0   ORestart n disabled
     begin          X-Begin n (a root chooses its selection; a child must be fresh)
     step ...       X-Step n (only while the selection is fresh)
     divert/leave   X-Divert n / X-Leave n (the core rule, or the move to Unloading when the selection went stale)
     undo, retire, unloaded, remove   the core rules

   Keys are compared as strings: the calculus key ([scope], y), with scope [Sp j; ...; Rt i] innermost
   first, reads as "i/.../j::y", which is how rt.js writes them. A put or provide must address the key
   the calculus's next instruction addresses, so name resolution (private dependencies, the selection of
   exported names) is checked too. After every event the fibers' lifecycle states and disposed flags,
   and every binding (owner and multiset of contributions), must agree; where rt settles, kstep must be
   quiet. The first disagreement ends the case.

   External reads (KEYS_LIB=ext, keys/theories/KeysAsync.v): a case may carry [world w], and component
   bodies may hold reads [ext.e[branch 0][branch 1]]. The keys table is built from the bodies unfolded by
   the world ([kunfold], Async.unfold over names); by [ka_tables] the other order (lift, then unfold)
   gives the same table, and by [ka_step] kstep on it is the reference. An answered read has no label
   after unfolding: rt reports [step i ext], and the fiber must be loading with nothing changed.

   Output, one line per case:  <id> ok  |  <id> diverge <event#> <kind> <detail> *)

open Keyscalc

exception Diverge of string * string

let sigma = _UU03a3_L
let split_on c s = List.filter (fun x -> x <> "") (String.split_on_char c s)
let ints s = if s = "-" then [] else List.map int_of_string (split_on ',' s)

let rec prog_of = function
  | [] -> kdone
  | s :: r -> (
      match split_on '.' s with
      | [ "op"; k; x; _ ] -> kput (int_of_string k) (int_of_string x) (prog_of r)
      | [ "provide"; k ] -> kprovide (int_of_string k) (prog_of r)
      | [ "spawn"; c ] -> kspawn (int_of_string c) (prog_of r)
      | _ -> failwith ("bad instruction " ^ s))

(* 组件体 -> 名字上的扩展程序 (errors/Async.v 的 EProg). 指令以 ; 分隔, 外部读取写成 ext.e[分支 0][分支 1],
   分支可以嵌套 (与 ../rt/replay.ml 相同, 这里没有 fail). *)
let eprog_of (s : string) : kEProg =
  let n = String.length s in
  let pos = ref 0 in
  let rec seq () =
    if !pos >= n || s.[!pos] = ']' then kedone
    else
      let start = !pos in
      while !pos < n && s.[!pos] <> ';' && s.[!pos] <> '[' && s.[!pos] <> ']' do incr pos done;
      let word = String.sub s start (!pos - start) in
      match split_on '.' word with
      | [ "ext"; e ] ->
          let b0 = branch () in
          let b1 = branch () in
          if !pos < n && s.[!pos] = ';' then failwith "instructions after ext";
          keext (int_of_string e) b0 b1
      | ws -> (
          if !pos < n && s.[!pos] = ';' then incr pos;
          match ws with
          | [ "op"; k; x; _ ] -> keput (int_of_string k) (int_of_string x) (seq ())
          | [ "provide"; k ] -> keprovide (int_of_string k) (seq ())
          | [ "spawn"; c ] -> kespawn (int_of_string c) (seq ())
          | _ -> failwith ("bad instruction " ^ word))
  and branch () =
    if !pos >= n || s.[!pos] <> '[' then failwith ("expected [ in " ^ s);
    incr pos;
    let p = seq () in
    if !pos >= n || s.[!pos] <> ']' then failwith ("expected ] in " ^ s);
    incr pos;
    p
  in
  if s = "-" then kedone else seq ()

(* 用例的世界 (gen-ext.mjs 的 WORLDS): 组件 c 对请求 e 的回答; 没有 world 行的用例没有读取 *)
let world_of w c e =
  match w with
  | 0 -> Some 0
  | 1 -> Some 1
  | 2 -> Some ((c + e) mod 2)
  | _ -> None

let dep_of s =
  match s.[0] with
  | 'g' -> kglobal (int_of_string (String.sub s 1 (String.length s - 1)))
  | 'l' -> klocal (int_of_string (String.sub s 1 (String.length s - 1)))
  | _ -> failwith ("bad dependency " ^ s)

let show_label = function
  | OInsert c -> Printf.sprintf "X-Insert(c%d)" c
  | ODispose n -> Printf.sprintf "ODispose(%d)" n
  | OReset n -> Printf.sprintf "OReset(%d)" n
  | LBegin n -> Printf.sprintf "X-Begin(%d)" n
  | LStep n -> Printf.sprintf "X-Step(%d)" n
  | LDivert n -> Printf.sprintf "X-Divert(%d)" n
  | LLeave n -> Printf.sprintf "X-Leave(%d)" n
  | LUndo n -> Printf.sprintf "LUndo(%d)" n
  | LRetireChild n -> Printf.sprintf "LRetireChild(%d)" n
  | LUnloaded n -> Printf.sprintf "LUnloaded(%d)" n
  | LRemove n -> Printf.sprintf "LRemove(%d)" n
  | OReact (n, i) -> Printf.sprintf "X-React(%d,%d)" n i
  | ORestart n -> Printf.sprintf "ORestart(%d)" n

let scope_str s =
  String.concat "/"
    (List.rev_map (function Rt i -> string_of_int i | Sp j -> string_of_int j | Re (i, t) -> Printf.sprintf "re%d.%d" i t) s)
let key_str (s, y) = scope_str s ^ "::" ^ string_of_int y

type rs = {
  comps : (int, kX) Hashtbl.t;
  mutable gamma : kState;
  name : (int, int) Hashtbl.t; (* rt id -> calculus name *)
  id : (int, int) Hashtbl.t;   (* calculus name -> rt id *)
  mutable keys : int list;
  mutable world : int; (* 世界的编号, -1: 没有 *)
}

let xprog r c = Hashtbl.find r.comps c
let fiber r n = fibers sigma r.gamma n
let life_of r n = match fiber r n with Some f -> Some f.life0 | None -> None
let name_of r i =
  match Hashtbl.find_opt r.name i with Some n -> n | None -> raise (Diverge ("unknown-fiber", string_of_int i))
let id_of r n = match Hashtbl.find_opt r.id n with Some i -> string_of_int i | None -> "?"
let bind r i n = Hashtbl.replace r.name i n; Hashtbl.replace r.id n i

let tag = function
  | None -> "DISPOSED"
  | Some (Inactive None) -> "PENDING"
  | Some (Inactive (Some _)) -> "FAILED"
  | Some (Loading _) -> "LOADING"
  | Some (Active _) -> "ACTIVE"
  | Some (Unloading _) -> "UNLOADING"

let show_instr = function
  | Some ((0, _), _) -> "PDone"
  | Some ((1, _), _) -> "PFail"
  | Some ((2, Some k), [ v ]) -> Printf.sprintf "POp(%s,+%d)" (key_str k) v
  | Some ((3, Some k), _) -> Printf.sprintf "PProvide(%s)" (key_str k)
  | Some ((4, _), _) -> "PSpawn"
  | Some _ -> "?"
  | None -> "(not loading)"

let next_instr r n = match life_of r n with Some (Loading (p, _, _)) -> Some (kinstr p) | _ -> None

let step r l why =
  match kkstep (xprog r) r.gamma l with
  | Some g -> r.gamma <- g
  | None ->
      let extra =
        match l with
        | LUndo n | LRetireChild n -> (
            match life_of r n with
            | Some (Unloading (acc, _, _)) when held sigma r.gamma n acc ->
                "; guard: another installed fiber still resolves a provision of this fiber"
            | l -> "; calculus is " ^ tag l)
        | LStep n -> "; calculus next is " ^ show_instr (next_instr r n)
        | ODispose n | OReset n | ORestart n | LBegin n | LDivert n | LLeave n | LUnloaded n | LRemove n ->
            "; calculus is " ^ tag (life_of r n)
        | _ -> ""
      in
      let kind = if String.length extra > 8 && String.sub extra 0 8 = "; guard:" then "guard" else "disabled" in
      raise (Diverge (kind, Printf.sprintf "%s (%s)%s" (show_label l) why extra))

type snap = { fs : (int * string * bool) list; bs : (string * int * int list) list }

let parse_snap parts =
  let fs = ref [] and bs = ref [] and mode = ref ' ' in
  List.iter
    (fun w ->
      match w with
      | "|" -> ()
      | "F" -> mode := 'F'
      | "B" -> mode := 'B'
      | _ -> (
          match (!mode, split_on '=' w) with
          | 'F', [ i; st ] ->
              let d = String.length st > 0 && st.[String.length st - 1] = '!' in
              let st = if d then String.sub st 0 (String.length st - 1) else st in
              fs := (int_of_string i, st, d) :: !fs
          | 'B', [ k; rest ] -> (
              match split_on ':' rest with
              | [ o; vs ] -> bs := (k, int_of_string o, if vs = "." then [] else ints vs) :: !bs
              | _ -> failwith ("bad binding " ^ w))
          | _ -> failwith ("bad snapshot word " ^ w)))
    parts;
  { fs = List.rev !fs; bs = List.rev !bs }

(* every binding of the calculus: on the scope of some present fiber, at one of the library's names *)
let calc_bindings r =
  let out = ref [] in
  List.iter
    (fun n ->
      match fiber r n with
      | Some f ->
          let s = f.comp.scope0 in
          List.iter
            (fun y -> match kbinding r.gamma s y with Some (o, vs) -> out := (key_str (s, y), o, List.sort compare vs) :: !out | None -> ())
            r.keys
      | None -> ())
    (List.init r.gamma.next (fun n -> n));
  List.sort_uniq compare !out

let compare_state r snap =
  List.iter
    (fun (i, st, d) ->
      let n = name_of r i in
      let calc = tag (life_of r n) in
      let cd = match fiber r n with Some f -> f.disposed | None -> false in
      if calc <> st || (st <> "DISPOSED" && cd <> d) then
        raise
          (Diverge
             ( "fiber-state",
               Printf.sprintf "fiber %d: rt %s%s, calculus %s%s" i st (if d then "!" else "") calc (if cd then "!" else "") )))
    snap.fs;
  let show vs = match vs with [] -> "." | _ -> String.concat "," (List.map string_of_int vs) in
  let calc = calc_bindings r in
  List.iter
    (fun (k, o, vs) ->
      match List.find_opt (fun (k', _, _) -> k' = k) calc with
      | Some (_, o', vs') ->
          if string_of_int o <> id_of r o' || vs <> vs' then
            raise (Diverge ("binding", Printf.sprintf "key %s: rt %d:%s, calculus %s:%s" k o (show vs) (id_of r o') (show vs')))
      | None -> raise (Diverge ("binding", Printf.sprintf "key %s: rt bound by %d, calculus unbound" k o)))
    snap.bs;
  List.iter
    (fun (k, o', _) ->
      if not (List.exists (fun (k', _, _) -> k' = k) snap.bs) then
        raise (Diverge ("binding", Printf.sprintf "key %s: rt unbound, calculus bound by %s" k (id_of r o'))))
    calc

let expect_instr r n ok what =
  let got = next_instr r n in
  if not (ok got) then raise (Diverge ("instr", Printf.sprintf "rt %s on %s; calculus next is %s" what (id_of r n) (show_instr got)))

let event r words =
  let fib i = name_of r (int_of_string i) in
  match words with
  | [ "insert"; i; c ] ->
      let n = r.gamma.next in
      step r (OInsert (int_of_string c)) "insert";
      bind r (int_of_string i) n
  | [ "refuse"; c ] -> (
      match kkstep (xprog r) r.gamma (OInsert (int_of_string c)) with
      | None -> ()
      | Some _ -> raise (Diverge ("insert", Printf.sprintf "rt refuses c%s; X-Insert is enabled" c)))
  | [ "dispose"; i; "1" ] -> step r (ODispose (fib i)) "dispose"
  | [ "dispose"; _; _ ] -> ()
  | [ "restart"; i; ch ] -> (
      let n = fib i in
      match (ch, kkstep (xprog r) r.gamma (ORestart n)) with
      | "1", _ -> step r (ORestart n) "restart"
      | _, None -> ()
      | _, Some _ -> raise (Diverge ("restart", Printf.sprintf "rt ignores restart of %s; ORestart is enabled" i)))
  | [ "begin"; i ] -> step r (LBegin (fib i)) "begin"
  | [ "divert"; i ] -> step r (LDivert (fib i)) "divert"
  | [ "leave"; i ] -> step r (LLeave (fib i)) "leave"
  | [ "undo"; i ] -> step r (LUndo (fib i)) "undo"
  | [ "unloaded"; i ] -> step r (LUnloaded (fib i)) "unloaded"
  | [ "remove"; i ] -> step r (LRemove (fib i)) "remove"
  | [ "retire"; i; m ] -> (
      let n = fib i and mm = fib m in
      match life_of r n with
      | Some (Unloading (USpawn m' :: _, _, _)) when m' = mm -> step r (LRetireChild n) "retire"
      | l -> raise (Diverge ("retire", Printf.sprintf "rt retires %s from %s; calculus is %s" m i (tag l))))
  | "step" :: i :: what -> (
      let n = fib i in
      (match what with
      | [ "done" ] -> expect_instr r n (function Some ((0, _), _) -> true | _ -> false) "finishes loading"
      | [ "put"; k; v ] ->
          expect_instr r n
            (function Some ((2, Some k'), [ v' ]) -> key_str k' = k && v' = int_of_string v | _ -> false)
            ("puts on " ^ k)
      | [ "provide"; k ] ->
          expect_instr r n (function Some ((3, Some k'), _) -> key_str k' = k | _ -> false) ("provides " ^ k)
      | [ "spawn"; _ ] -> expect_instr r n (function Some ((4, _), _) -> true | _ -> false) "spawns"
      | [ "fail" ] -> ()
      | [ "ext" ] -> ()
      | _ -> failwith ("bad step " ^ String.concat " " what));
      if what = [ "ext" ] then (
        (* 回答了的读取: 展开之后没有标签, 只要求 fiber 在加载 (状态之后照常比较) *)
        match life_of r n with
        | Some (Loading _) -> ()
        | l -> raise (Diverge ("ext", Printf.sprintf "rt reads on %s; calculus is %s" i (tag l))))
      else
      let m = r.gamma.next in
      step r (LStep n) (String.concat " " what);
      match what with [ "spawn"; c ] -> bind r (int_of_string c) m | _ -> ())
  | [ "clear"; i ] -> raise (Diverge ("clear", "rt clears the failure of " ^ i ^ "; Scoped.v has no VClear"))
  | _ -> failwith ("bad event " ^ String.concat " " words)

let () =
  let ic = open_in Sys.argv.(1) in
  let fresh () = { comps = Hashtbl.create 16; gamma = kinit; name = Hashtbl.create 8; id = Hashtbl.create 8; keys = []; world = -1 } in
  let r = ref (fresh ()) and id = ref "" and nev = ref 0 and verdict = ref None in
  (try
     while true do
       let line = input_line ic in
       let words = split_on ' ' line in
       match words with
       | [ "case"; i ] -> r := fresh (); id := i; nev := 0; verdict := None
       | [ "comp"; c; deps; privs; exps; body; inst ] ->
           let deps = if deps = "-" then [] else List.map dep_of (split_on ',' deps) in
           let exps = if exps = "-" then [] else List.map (fun e -> match split_on ':' e with [ k; p ] -> (int_of_string k, int_of_string p) | _ -> failwith e) (split_on ',' exps) in
           let c = int_of_string c in
           Hashtbl.replace !r.comps c
             (kcomp deps (ints privs) (List.map fst exps) exps (kunfold (world_of !r.world c) (eprog_of body)) (int_of_string inst))
       | [ "world"; w ] -> !r.world <- int_of_string w
       | [ "keys"; ks ] -> !r.keys <- ints ks
       | "end" :: _ -> print_endline (match !verdict with None -> !id ^ " ok" | Some v -> !id ^ " " ^ v)
       | _ when !verdict <> None -> ()
       | _ -> (
           incr nev;
           try
             match words with
             | "ev" :: rest ->
                 let rec cut acc = function
                   | "|" :: tl -> (List.rev acc, "|" :: tl)
                   | w :: tl -> cut (w :: acc) tl
                   | [] -> (List.rev acc, [])
                 in
                 let ev, snapw = cut [] rest in
                 event !r ev;
                 compare_state !r (parse_snap snapw)
             | [ "settled" ] -> (
                 match kenabled (xprog !r) !r.gamma with
                 | [] -> ()
                 | ls -> raise (Diverge ("not-quiet", "rt settled; calculus can still take " ^ String.concat "," (List.map show_label ls))))
             | [ "stuck" ] -> raise (Diverge ("stuck", "rt did not settle"))
             | _ -> failwith ("bad line " ^ line)
           with Diverge (kind, detail) -> verdict := Some (Printf.sprintf "diverge %d %s %s" !nev kind detail))
     done
   with End_of_file -> ());
  close_in ic
