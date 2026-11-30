(* Replay rt.js runs with optional dependencies or scoped reactions on the extracted steps of
   keys/theories/KeysOptional.v (kostep) and KeysIntersect.v (kistep), one label per rt step.

   Usage: replay <trace.txt>   (the output of keysext/run.mjs; its first line names the mode)

   The mapping is the one of ../keys/replay.ml, with the step of the composition in place of kstep:

     begin          X-Begin n: optional re-chooses presence (orecomp), intersect lets a reaction child
                    choose what it did not inherit (own); then the keys X-Begin
     step ...       X-Step n (optional: only while presence and selection are current)
     divert/leave   X-Divert n / X-Leave n (or the forced move to Unloading when stale)
     react p c i e  K-React p i e (intersect): the child c gets the calculus's next name
     read n 0|1     not a step: rt read its optional name; it must be absent / present exactly when the
                    calculus chose it absent / present at the fiber's begin
     noop n         not a step (rt registering a handler)

   Names y >= 10 are agent entries, written `a#(y-10)` by rt.js. After every event the fibers' states,
   disposed flags and every binding must agree; where rt settles, the calculus must be quiet.

   Output, one line per case:  <id> ok  |  <id> diverge <event#> <kind> <detail> *)

open Keysextcalc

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
let body_of s = prog_of (if s = "-" then [] else split_on ';' s)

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

let name_str y = if y >= 10 then Printf.sprintf "a#%d" (y - 10) else string_of_int y

let tag = function
  | None -> "DISPOSED"
  | Some (Inactive None) -> "PENDING"
  | Some (Inactive (Some _)) -> "FAILED"
  | Some (Loading _) -> "LOADING"
  | Some (Active _) -> "ACTIVE"
  | Some (Unloading _) -> "UNLOADING"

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

(* comp <c> <deps> <opt> <privs> <exports> <body> <bodyP> <handlers> <inst> *)
type desc = { deps : int dep list; opt : int list; privs : int list; exps : (int * int) list;
              body : string; bodyp : string; handlers : int list; inst : int }

module type MODE = sig
  type c
  type tbl
  val init : (kKey, c) state
  val mk : desc -> tbl
  val core : (int -> tbl) -> (kKey, c) state -> int label -> (kKey, c) state option
  val react : (int -> tbl) -> (kKey, c) state -> int -> int -> int -> (kKey, c) state option
  val enabled : (int -> tbl) -> (kKey, c) state -> int label list
  val scope_of : c -> scope
  val presence : c -> int list option
end

module Optional : MODE = struct
  type c = oXC
  type tbl = oComp
  let init = koinit
  let mk d = kocomp d.deps d.opt d.privs (List.map fst d.exps) d.exps (body_of d.body) (body_of d.bodyp) d.inst
  let core t g l = kostep' t g l
  let react _ _ _ _ _ = None
  let enabled = koenabled
  let scope_of (x : c) = x.scope0
  let presence (x : c) = Some (snd x.base)
end

module Intersect : MODE = struct
  type c = iXC
  type tbl = iComp
  let init = kiinit
  let mk d = kicomp d.deps d.privs (List.map fst d.exps) d.exps (body_of d.body) d.handlers d.inst
  let core t g l = kistep' t g (kicore l)
  let react t g n i e = kistep' t g (kireact n i e)
  let enabled = kienabled
  let scope_of (x : c) = x.scope0
  let presence _ = None
end

let scope_str s =
  String.concat "/"
    (List.rev_map (function Rt i -> string_of_int i | Sp j -> string_of_int j | Re (i, t) -> Printf.sprintf "re%d.%d" i t) s)

module Replay (M : MODE) = struct
  type rs = {
    comps : (int, M.tbl) Hashtbl.t;
    mutable gamma : (kKey, M.c) state;
    name : (int, int) Hashtbl.t;
    id : (int, int) Hashtbl.t;
    mutable keys : int list;
  }

  let key_str (s, y) = scope_str s ^ "::" ^ name_str y
  let tbl r c = Hashtbl.find r.comps c
  let fiber r n = fibers sigma r.gamma n
  let life_of r n = match fiber r n with Some f -> Some f.life0 | None -> None
  let name_of r i = match Hashtbl.find_opt r.name i with Some n -> n | None -> raise (Diverge ("unknown-fiber", string_of_int i))
  let id_of r n = match Hashtbl.find_opt r.id n with Some i -> string_of_int i | None -> "?"
  let bind r i n = Hashtbl.replace r.name i n; Hashtbl.replace r.id n i

  let show_instr = function
    | Some ((0, _), _) -> "PDone"
    | Some ((1, _), _) -> "PFail"
    | Some ((2, Some k), [ v ]) -> Printf.sprintf "POp(%s,+%d)" (key_str k) v
    | Some ((3, Some k), _) -> Printf.sprintf "PProvide(%s)" (key_str k)
    | Some ((4, _), _) -> "PSpawn"
    | Some _ -> "?"
    | None -> "(not loading)"

  let next_instr r n = match life_of r n with Some (Loading (p, _, _)) -> Some (xinstr p) | _ -> None

  let fail_detail r l why =
    let extra =
      match l with
      | LUndo n | LRetireChild n -> (
          match life_of r n with
          | Some (Unloading (acc, _, _)) when held sigma r.gamma n acc -> "; guard: another installed fiber still resolves a provision of this fiber"
          | l -> "; calculus is " ^ tag l)
      | LStep n -> "; calculus next is " ^ show_instr (next_instr r n)
      | ODispose n | OReset n | ORestart n | LBegin n | LDivert n | LLeave n | LUnloaded n | LRemove n -> "; calculus is " ^ tag (life_of r n)
      | _ -> ""
    in
    let kind = if String.length extra > 8 && String.sub extra 0 8 = "; guard:" then "guard" else "disabled" in
    raise (Diverge (kind, Printf.sprintf "%s (%s)%s" (show_label l) why extra))

  let step r l why = match M.core (tbl r) r.gamma l with Some g -> r.gamma <- g | None -> fail_detail r l why

  let calc_bindings r =
    let out = ref [] in
    List.iter
      (fun n ->
        match fiber r n with
        | Some f ->
            let s = M.scope_of f.comp in
            List.iter (fun y -> match xbinding r.gamma s y with Some (o, vs) -> out := (key_str (s, y), o, List.sort compare vs) :: !out | None -> ()) r.keys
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
          raise (Diverge ("fiber-state", Printf.sprintf "fiber %d: rt %s%s, calculus %s%s" i st (if d then "!" else "") calc (if cd then "!" else ""))))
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
      (fun (k, o', _) -> if not (List.exists (fun (k', _, _) -> k' = k) snap.bs) then raise (Diverge ("binding", Printf.sprintf "key %s: rt unbound, calculus bound by %s" k (id_of r o'))))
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
        match M.core (tbl r) r.gamma (OInsert (int_of_string c)) with
        | None -> ()
        | Some _ -> raise (Diverge ("insert", Printf.sprintf "rt refuses c%s; X-Insert is enabled" c)))
    | [ "dispose"; i; "1" ] -> step r (ODispose (fib i)) "dispose"
    | [ "dispose"; _; _ ] -> ()
    | [ "restart"; i; ch ] -> (
        let n = fib i in
        match (ch, M.core (tbl r) r.gamma (ORestart n)) with
        | "1", _ -> step r (ORestart n) "restart"
        | _, None -> ()
        | _, Some _ -> raise (Diverge ("restart", Printf.sprintf "rt ignores restart of %s; ORestart is enabled" i)))
    | [ "react"; p; c; i; e ] -> (
        let n = fib p and m = r.gamma.next in
        match M.react (tbl r) r.gamma n (int_of_string i) (int_of_string e) with
        | Some g -> r.gamma <- g; bind r (int_of_string c) m
        | None -> raise (Diverge ("react", Printf.sprintf "rt reacts on %s at e=%s; K-React disabled, calculus is %s" p e (tag (life_of r n)))))
    | [ "read"; i; present ] -> (
        let n = fib i in
        match fiber r n with
        | Some f -> (
            match M.presence f.comp with
            | Some s ->
                let calc = if s <> [] then "1" else "0" in
                if calc <> present then raise (Diverge ("presence", Printf.sprintf "fiber %s: rt reads its optional name %s, calculus chose it %s" i (if present = "1" then "present" else "absent") (if calc = "1" then "present" else "absent")))
            | None -> ())
        | None -> raise (Diverge ("presence", "rt reads on a fiber the calculus does not have")))
    | [ "noop"; _ ] -> ()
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
        | [ "put"; k; v ] -> expect_instr r n (function Some ((2, Some k'), [ v' ]) -> key_str k' = k && v' = int_of_string v | _ -> false) ("puts on " ^ k)
        | [ "provide"; k ] -> expect_instr r n (function Some ((3, Some k'), _) -> key_str k' = k | _ -> false) ("provides " ^ k)
        | [ "spawn"; _ ] -> expect_instr r n (function Some ((4, _), _) -> true | _ -> false) "spawns"
        | [ "fail" ] -> ()
        | _ -> failwith ("bad step " ^ String.concat " " what));
        let m = r.gamma.next in
        step r (LStep n) (String.concat " " what);
        match what with [ "spawn"; c ] -> bind r (int_of_string c) m | _ -> ())
    | [ "clear"; i ] -> raise (Diverge ("clear", "rt clears the failure of " ^ i ^ "; the composition has no VClear"))
    | _ -> failwith ("bad event " ^ String.concat " " words)

  let run ic =
    let fresh () = { comps = Hashtbl.create 16; gamma = M.init; name = Hashtbl.create 8; id = Hashtbl.create 8; keys = [] } in
    let r = ref (fresh ()) and id = ref "" and nev = ref 0 and verdict = ref None in
    try
      while true do
        let line = input_line ic in
        let words = split_on ' ' line in
        match words with
        | [ "case"; i ] -> r := fresh (); id := i; nev := 0; verdict := None
        | [ "comp"; c; deps; opt; privs; exps; body; bodyp; handlers; inst ] ->
            let deps = if deps = "-" then [] else List.map dep_of (split_on ',' deps) in
            let exps = if exps = "-" then [] else List.map (fun e -> match split_on ':' e with [ k; p ] -> (int_of_string k, int_of_string p) | _ -> failwith e) (split_on ',' exps) in
            Hashtbl.replace !r.comps (int_of_string c)
              (M.mk { deps; opt = ints opt; privs = ints privs; exps; body; bodyp; handlers = ints handlers; inst = int_of_string inst })
        | [ "keys"; ks ] -> !r.keys <- ints ks
        | "end" :: _ -> print_endline (match !verdict with None -> !id ^ " ok" | Some v -> !id ^ " " ^ v)
        | _ when !verdict <> None -> ()
        | _ -> (
            incr nev;
            try
              match words with
              | "ev" :: rest ->
                  let rec cut acc = function "|" :: tl -> (List.rev acc, "|" :: tl) | w :: tl -> cut (w :: acc) tl | [] -> (List.rev acc, []) in
                  let ev, snapw = cut [] rest in
                  event !r ev;
                  compare_state !r (parse_snap snapw)
              | [ "settled" ] -> (
                  match M.enabled (tbl !r) !r.gamma with
                  | [] -> ()
                  | ls -> raise (Diverge ("not-quiet", "rt settled; calculus can still take " ^ String.concat "," (List.map show_label ls))))
              | [ "stuck" ] -> raise (Diverge ("stuck", "rt did not settle"))
              | _ -> failwith ("bad line " ^ line)
            with Diverge (kind, detail) -> verdict := Some (Printf.sprintf "diverge %d %s %s" !nev kind detail))
      done
    with End_of_file -> ()
end

module RO = Replay (Optional)
module RI = Replay (Intersect)

let () =
  let ic = open_in Sys.argv.(1) in
  (match split_on ' ' (input_line ic) with
  | [ "mode"; "optional" ] -> RO.run ic
  | [ "mode"; "intersect" ] -> RI.run ic
  | l -> failwith ("bad mode line " ^ String.concat " " l));
  close_in ic
