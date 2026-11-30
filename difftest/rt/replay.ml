(* Replay rt.js runs on the extracted calculus, one label per rt step.

   Usage: replay <trace.txt>   (the output of rt/run.mjs)

   rt.js steps one fiber at a time, and each of its steps is meant to be one
   calculus label. So, unlike calc/replay.ml (which maps Cordis events), the
   mapping here is one-to-one:

     insert i c        OInsert c            refuse c       OInsert c disabled
     dispose i 1       ODispose n           dispose i 0    (fiber gone; nothing)
     reset i 1         OReset n             reset i 0      OReset n disabled
     restart i 1       ORestart n           restart i 0    ORestart n disabled
     begin             LBegin n             step ...       LStep n
     divert            LDivert n            leave          LLeave n
     undo              LUndo n              retire i m     LRetireChild n
     unloaded          LUnloaded n          remove         LRemove n
     clear             VClear n             (errors/ViewFail.v: a failure counts for its view)
     react n i e m     I-React n i e        (theories/Ext/Intersect.v: the i-th handler family of n
                                            instantiated at payload e; rt's scoped reactions)

   [step] must accept every label; afterwards every fiber's lifecycle state
   and disposed flag, and every binding's owner and multiset of
   contributions, must agree with rt's snapshot. Where rt settles, the
   calculus must be quiet. The first disagreement ends the case.

   Output, one line per case:  <id> ok  |  <id> diverge <event#> <kind> <detail> *)

open Calculus

exception Diverge of string * string

let split_on c s = List.filter (fun x -> x <> "") (String.split_on_char c s)
let ints s = if s = "-" then [] else List.map int_of_string (split_on ',' s)

(* 组件体 -> 扩展程序 (errors/Async.v 的 EProg). 指令以 ; 分隔, 外部读取写成 ext.e[分支 0][分支 1], 分支可以嵌套. *)
let eprog_of (s : string) : lEProg =
  let n = String.length s in
  let pos = ref 0 in
  let rec seq () =
    if !pos >= n || s.[!pos] = ']' then ledone
    else
      let start = !pos in
      while !pos < n && s.[!pos] <> ';' && s.[!pos] <> '[' && s.[!pos] <> ']' do incr pos done;
      let word = String.sub s start (!pos - start) in
      match split_on '.' word with
      | [ "ext"; e ] ->
          let b0 = branch () in
          let b1 = branch () in
          if !pos < n && s.[!pos] = ';' then failwith "instructions after ext";
          leext (int_of_string e) b0 b1
      | ws -> (
          if !pos < n && s.[!pos] = ';' then incr pos;
          match ws with
          | [ "op"; k; x; _ ] -> leput (int_of_string k) (int_of_string x) (seq ())
          | [ "provide"; k ] -> leprovide (int_of_string k) (seq ())
          | [ "spawn"; c ] -> lespawn (int_of_string c) (seq ())
          | [ "fail" ] -> lefail
          | _ -> failwith ("bad instruction " ^ word))
  and branch () =
    if !pos >= n || s.[!pos] <> '[' then failwith ("expected [ in " ^ s);
    incr pos;
    let p = seq () in
    if !pos >= n || s.[!pos] <> ']' then failwith ("expected ] in " ^ s);
    incr pos;
    p
  in
  if s = "-" then ledone else seq ()

(* 用例的世界 (rt/gen-ext.mjs 的 WORLDS): 组件 c 对请求 e 的回答; 没有 world 行的用例全拒 (它们的组件没有读取) *)
let world_of w c e =
  match w with
  | 0 -> Some 0
  | 1 -> Some 1
  | 3 -> [| Some 0; Some 1; None |].((c + e) mod 3)
  | _ -> None

let show_label = function
  | OInsert c -> Printf.sprintf "OInsert(c%d)" c
  | ODispose n -> Printf.sprintf "ODispose(%d)" n
  | OReset n -> Printf.sprintf "OReset(%d)" n
  | LBegin n -> Printf.sprintf "LBegin(%d)" n
  | LStep n -> Printf.sprintf "LStep(%d)" n
  | LDivert n -> Printf.sprintf "LDivert(%d)" n
  | LLeave n -> Printf.sprintf "LLeave(%d)" n
  | LUndo n -> Printf.sprintf "LUndo(%d)" n
  | LRetireChild n -> Printf.sprintf "LRetireChild(%d)" n
  | LUnloaded n -> Printf.sprintf "LUnloaded(%d)" n
  | LRemove n -> Printf.sprintf "LRemove(%d)" n
  | OReact (n, i) -> Printf.sprintf "OReact(%d,%d)" n i
  | ORestart n -> Printf.sprintf "ORestart(%d)" n

type rs = {
  comps : (int, lIComp) Hashtbl.t;
  mutable gamma : lState;
  name : (int, int) Hashtbl.t; (* rt id -> calculus name *)
  id : (int, int) Hashtbl.t;   (* calculus name -> rt id *)
  mutable keys : int list;
  mutable world : int;                 (* 世界的编号, -1: 全拒 *)
  eprogs : (int, lEProg) Hashtbl.t;    (* 组件 -> 扩展程序 *)
  cursor : (int, lEProg) Hashtbl.t;    (* 加载中的 fiber -> 它在扩展程序里走到哪 (核对外部读取与失败的种类) *)
}

(* every label but I-React runs under the table without handlers (Intersect.v's progE None) *)
let iprog r c = Hashtbl.find r.comps c
let prog r = lprogN (iprog r)
let core r = r.gamma.vcore
let fiber r n = (core r).fibers n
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

let show_undo r = function
  | UOp (k, _, _, _) -> Printf.sprintf "UOp(k%d)" k
  | UProv (k, _) -> Printf.sprintf "UProv(k%d)" k
  | USpawn m -> Printf.sprintf "USpawn(%s)" (id_of r m)

let show_instr = function
  | Some (0, _) -> "PDone"
  | Some (1, _) -> "PFail"
  | Some (2, [ k; v ]) -> Printf.sprintf "POp(k%d,+%d)" k v
  | Some (3, [ k ]) -> Printf.sprintf "PProvide(k%d)" k
  | Some (4, [ c ]) -> Printf.sprintf "PSpawn(c%d)" c
  | Some _ -> "?"
  | None -> "(not loading)"

let next_instr r n = match life_of r n with Some (Loading (p, _, _)) -> Some (linstr p) | _ -> None

let step r l why =
  match lstep (prog r) r.gamma (VCore l) with
  | Some g -> r.gamma <- g
  | None ->
      let extra =
        match l with
        | LUndo n | LRetireChild n -> (
            match life_of r n with
            | Some (Unloading (acc, _, _)) when held _UU03a3_L (core r) n acc ->
                "; guard: another installed fiber still resolves a provision of this fiber"
            | Some (Unloading (u :: _, _, _)) -> "; calculus head is " ^ show_undo r u
            | l -> "; calculus is " ^ tag l)
        | LStep n -> "; calculus next is " ^ show_instr (next_instr r n)
        | ODispose n | OReset n | ORestart n | LBegin n | LDivert n | LLeave n | LUnloaded n | LRemove n ->
            "; calculus is " ^ tag (life_of r n)
        | _ -> ""
      in
      let kind = if String.length extra > 8 && String.sub extra 0 8 = "; guard:" then "guard" else "disabled" in
      raise (Diverge (kind, Printf.sprintf "%s (%s)%s" (show_label l) why extra))

type snap = { fs : (int * string * bool) list; bs : (int * int * int list) list }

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
              | [ o; vs ] -> bs := (int_of_string k, int_of_string o, if vs = "." then [] else ints vs) :: !bs
              | _ -> failwith ("bad binding " ^ w))
          | _ -> failwith ("bad snapshot word " ^ w)))
    parts;
  { fs = List.rev !fs; bs = List.rev !bs }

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
  List.iter
    (fun k ->
      match (List.find_opt (fun (k', _, _) -> k' = k) snap.bs, lbinding (core r) k) with
      | None, None -> ()
      | Some (_, o, vs), Some (o', vs') ->
          let vs' = List.sort compare vs' in
          if string_of_int o <> id_of r o' || vs <> vs' then
            raise
              (Diverge ("binding", Printf.sprintf "key %d: rt %d:%s, calculus %s:%s" k o (show vs) (id_of r o') (show vs')))
      | Some (_, o, _), None -> raise (Diverge ("binding", Printf.sprintf "key %d: rt bound by %d, calculus unbound" k o))
      | None, Some (o', _) -> raise (Diverge ("binding", Printf.sprintf "key %d: rt unbound, calculus bound by %s" k (id_of r o'))))
    r.keys

let expect_instr r n want what =
  let got = next_instr r n in
  if got <> Some want then
    raise (Diverge ("instr", Printf.sprintf "rt %s on %s; calculus next is %s" what (id_of r n) (show_instr got)))

(* 失败的种类 (errors/AsyncKind.v): 扩展程序停在被拒的读取上是 external, 停在 EFail 上是 program; 提供与 spawn 的冲突
   是 operation (不在 AsyncKind 的理想失败里, rt 也这样报). 其余的步推进游标. *)
let check_cursor r n i what =
  match Hashtbl.find_opt r.cursor n with
  | None -> ()
  | Some ep -> (
      let c = match fiber r n with Some f -> f.comp | None -> -1 in
      let want_kind =
        match ep with
        | EExt (e, _) -> if world_of r.world c e = None then Some "external" else None
        | EFail -> Some "program"
        | EProvide _ | ESpawn _ | EOp0 _ -> Some "operation"
        | EDone -> None
      in
      match what with
      | [ "fail"; kind ] -> (
          match want_kind with
          | Some k when k = kind -> ()
          | Some k -> raise (Diverge ("fail-kind", Printf.sprintf "rt load of %s failed as %s; the extended program says %s" i kind k))
          | None -> raise (Diverge ("fail-kind", Printf.sprintf "rt load of %s failed as %s; the extended program cannot fail here" i kind)))
      | [ "put"; _; _ ] -> (match ep with EOp0 (_, _, k) -> Hashtbl.replace r.cursor n (k (Obj.magic ())) | _ -> ())
      | [ "provide"; _ ] -> (match ep with EProvide (_, _, p) -> Hashtbl.replace r.cursor n p | _ -> ())
      | [ "spawn"; _ ] -> (match ep with ESpawn (_, p) -> Hashtbl.replace r.cursor n p | _ -> ())
      | _ -> ())

let event r words =
  let fib i = name_of r (int_of_string i) in
  match words with
  | [ "insert"; i; c ] ->
      let n = (core r).next in
      step r (OInsert (int_of_string c)) "insert";
      bind r (int_of_string i) n
  | [ "refuse"; c ] -> (
      match lstep (prog r) r.gamma (VCore (OInsert (int_of_string c))) with
      | None -> ()
      | Some _ -> raise (Diverge ("insert", Printf.sprintf "rt refuses c%s; OInsert is enabled" c)))
  | [ "dispose"; i; "1" ] -> step r (ODispose (fib i)) "dispose"
  | [ "dispose"; _; _ ] -> ()
  | [ "reset"; i; ch ] -> (
      let n = fib i in
      match (ch, lstep (prog r) r.gamma (VCore (OReset n))) with
      | "1", _ -> step r (OReset n) "reset"
      | _, None -> ()
      | _, Some _ -> raise (Diverge ("reset", Printf.sprintf "rt ignores reset of %s; OReset is enabled" i)))
  | [ "restart"; i; ch ] -> (
      let n = fib i in
      match (ch, lstep (prog r) r.gamma (VCore (ORestart n))) with
      | "1", _ -> step r (ORestart n) "restart"
      | _, None -> ()
      | _, Some _ -> raise (Diverge ("restart", Printf.sprintf "rt ignores restart of %s; ORestart is enabled" i)))
  | [ "clear"; i ] -> (
      let n = fib i in
      match lstep (prog r) r.gamma (VClear n) with
      | Some g -> r.gamma <- g
      | None -> raise (Diverge ("disabled", Printf.sprintf "VClear(%d) (clear); calculus is %s" n (tag (life_of r n)))))
  | [ "react"; p; i; e; m ] -> (
      let n = fib p and k = (core r).next in
      match lreact (iprog r) r.gamma n (int_of_string i) (int_of_string e) with
      | Some g -> r.gamma <- g; bind r (int_of_string m) k
      | None -> raise (Diverge ("react", Printf.sprintf "I-React(%d,%s,%s) is disabled; calculus is %s" n i e (tag (life_of r n)))))
  | [ "begin"; i ] ->
      let n = fib i in
      step r (LBegin n) "begin";
      (match fiber r n with
       | Some f -> (match Hashtbl.find_opt r.eprogs f.comp with Some ep -> Hashtbl.replace r.cursor n ep | None -> ())
       | None -> ())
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
  | [ "step"; i; "ext" ] -> (
      (* 回答了的外部读取: 核心里没有标签 (unfold 把它展开没了), 状态不变; 扩展程序上走进对应的分支 *)
      let n = fib i in
      let c = match fiber r n with Some f -> f.comp | None -> -1 in
      match Hashtbl.find_opt r.cursor n with
      | Some (EExt (e, k)) -> (
          match world_of r.world c e with
          | Some a -> Hashtbl.replace r.cursor n (k a)
          | None -> raise (Diverge ("ext", Printf.sprintf "rt read answered on %s; the world refuses request %d" i e)))
      | _ -> raise (Diverge ("ext", Printf.sprintf "rt reads on %s; the extended program is not at a read" i)))
  | "step" :: i :: what -> (
      let n = fib i in
      check_cursor r n i what;
      (match what with
      | [ "done" ] -> expect_instr r n (0, []) "finishes loading"
      | [ "put"; k; v ] -> expect_instr r n (2, [ int_of_string k; int_of_string v ]) ("puts on k" ^ k)
      | [ "provide"; k ] -> expect_instr r n (3, [ int_of_string k ]) ("provides k" ^ k)
      | [ "spawn"; _ ] | [ "fail" ] | [ "fail"; _ ] -> ()
      | _ -> failwith ("bad step " ^ String.concat " " what));
      let m = (core r).next in
      step r (LStep n) (String.concat " " what);
      match what with
      | [ "spawn"; c ] -> bind r (int_of_string c) m
      | "fail" :: _ -> (
          match life_of r n with
          | Some (Unloading (_, _, Some _)) -> ()
          | l -> raise (Diverge ("fail", Printf.sprintf "rt load of %s failed; calculus is %s" i (tag l))))
      | _ -> ())
  | _ -> failwith ("bad event " ^ String.concat " " words)

let () =
  let ic = open_in Sys.argv.(1) in
  let fresh () = { comps = Hashtbl.create 16; gamma = linit; name = Hashtbl.create 8; id = Hashtbl.create 8; keys = [];
                  world = -1; eprogs = Hashtbl.create 16; cursor = Hashtbl.create 8 } in
  let r = ref (fresh ()) and id = ref "" and nev = ref 0 and verdict = ref None in
  (try
     while true do
       let line = input_line ic in
       let words = split_on ' ' line in
       match words with
       | [ "case"; i ] -> r := fresh (); id := i; nev := 0; verdict := None
       | [ "world"; w ] -> !r.world <- int_of_string w
       | "comp" :: c :: deps :: provs :: body :: reacts ->
           let c = int_of_string c in
           let ep = eprog_of body in
           let bases = match reacts with [ b ] -> ints b | _ -> [] in
           Hashtbl.replace !r.eprogs c ep;
           (* 组件表是扩展程序按世界展开 (Async.unfold) 之后的核心表 *)
           Hashtbl.replace !r.comps c (licomp (ints deps) (ints provs) (lunfold (world_of !r.world c) ep) bases)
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
                 match lenabled (prog !r) !r.gamma with
                 | [] -> ()
                 | ls ->
                     raise (Diverge ("not-quiet", "rt settled; calculus can still take " ^ String.concat "," (List.map (function VCore l -> show_label l | VClear n -> Printf.sprintf "VClear(%d)" n) ls))))
             | [ "stuck" ] -> raise (Diverge ("stuck", "rt did not settle"))
             | _ -> failwith ("bad line " ^ line)
           with Diverge (kind, detail) -> verdict := Some (Printf.sprintf "diverge %d %s %s" !nev kind detail))
     done
   with End_of_file -> ());
  close_in ic
