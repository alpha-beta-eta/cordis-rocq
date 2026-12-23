(* Replay rt.js runs with local rewind on the executable EStep of
   ExtractRewind.v (theories/Ext/Rewind.v), one rule per rt step.

   Usage: replay <trace.txt>   (the output of rewind/run.mjs)

     insert i c      OInsert (c,[])          refuse c      OInsert disabled
     dispose i 1     ODispose n              restart i 1   ORestart n, or es_give by ORestart when n waits
     begin divert leave undo unloaded remove retire step   the core label (a read is a step:
                     an operation with the identity inverse, so it is on the undo stack) (es_run, es_undo,
                     es_rew_unloaded, es_unloaded by the phase of n)
     rewind i ks w   es_rewind (w: LDivert or LLeave)
     done i          es_done                 resume i      es_resume
     give i          es_give by LDivert      deeper i ks'  es_deeper

   The rule must apply; afterwards every fiber's lifecycle state (with the
   phase: REWINDING, WAITING, GIVING), disposed flag, and every binding's
   owner and contributions must agree with rt's snapshot. A put must be the
   next instruction of the calculus program: after done, resume and deeper
   that program is the one rwalk computed from the kept items. Where rt
   settles, the calculus must have no lifecycle label of a running fiber,
   no rewinding or giving-up fiber, and no waiting fiber that can resume or
   whose kept view changed.

   Output, one line per case:  <id> ok  |  <id> diverge <event#> <kind> <detail> *)

open Calculus

exception Diverge of string * string

let split_on c s = List.filter (fun x -> x <> "") (String.split_on_char c s)
let ints s = if s = "-" then [] else List.map int_of_string (split_on ',' s)

let prog_of (s : string) : rProg =
  let rec go = function
    | [] -> rdone
    | w :: rest -> (
        match split_on '.' w with
        | [ "op"; k; v ] -> rput (int_of_string k) (int_of_string v) (go rest)
        | [ "read"; k ] -> rread (int_of_string k) (go rest)
        | [ "provide"; k ] -> rprovide (int_of_string k) (go rest)
        | [ "spawn"; c ] -> rspawn (int_of_string c) (go rest)
        | _ -> failwith ("bad instruction " ^ w))
  in
  if s = "-" then rdone else go (split_on ';' s)

type rs = {
  comps : (int, rComp) Hashtbl.t;
  mutable gamma : rState;
  mutable ph : rPh;
  name : (int, int) Hashtbl.t;
  id : (int, int) Hashtbl.t;
  mutable keys : int list;
}

let base r c = Hashtbl.find r.comps c
let fiber r n = r.gamma.fibers n
let life_of r n = match fiber r n with Some f -> Some f.life0 | None -> None
let name_of r i =
  match Hashtbl.find_opt r.name i with Some n -> n | None -> raise (Diverge ("unknown-fiber", string_of_int i))
let id_of r n = match Hashtbl.find_opt r.id n with Some i -> string_of_int i | None -> "?"
let bind r i n = Hashtbl.replace r.name i n; Hashtbl.replace r.id n i

let tag r n =
  match (r.ph n, life_of r n) with
  | _, None -> "DISPOSED"
  | RRew _, _ -> "REWINDING"
  | RWait _, _ -> "WAITING"
  | RGive _, _ -> "GIVING"
  | RRun, Some (Inactive None) -> "PENDING"
  | RRun, Some (Inactive (Some _)) -> "FAILED"
  | RRun, Some (Loading _) -> "LOADING"
  | RRun, Some (Active _) -> "ACTIVE"
  | RRun, Some (Unloading _) -> "UNLOADING"

let show_ks ks = String.concat "," (List.map string_of_int ks)
let show_rl = function
  | RL l -> (
      match l with
      | OInsert (c, _) -> Printf.sprintf "OInsert(c%d)" c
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
      | ORestart n -> Printf.sprintf "ORestart(%d)" n)
  | RRewind (n, ks) -> Printf.sprintf "Rewind(%d,[%s])" n (show_ks ks)
  | RDone n -> Printf.sprintf "Done(%d)" n
  | RResume n -> Printf.sprintf "Resume(%d)" n
  | RGiveUp (n, b) -> Printf.sprintf "Give(%d,%s)" n (if b then "restart" else "divert")
  | RDeeper (n, ks) -> Printf.sprintf "Deeper(%d,[%s])" n (show_ks ks)

let enabled r l = restep (base r) r.gamma r.ph l <> None

let step r l n =
  match restep (base r) r.gamma r.ph l with
  | Some (g, ph) -> r.gamma <- g; r.ph <- ph
  | None ->
      let extra =
        match life_of r n with
        | Some (Unloading (u :: _, _, _)) -> (
            match u with
            | UOp (k, _, _, _) -> Printf.sprintf "; calculus head is UOp(k%d)" k
            | UProv (k, _) -> Printf.sprintf "; calculus head is UProv(k%d)" k
            | USpawn m -> Printf.sprintf "; calculus head is USpawn(%s)" (id_of r m))
        | _ -> ""
      in
      raise (Diverge ("disabled", Printf.sprintf "%s; calculus is %s%s" (show_rl l) (tag r n) extra))

(* the next instruction of n's program: (0, []) done, (2, [k; v]) put, (3, [k]) provide, (4, [c]) spawn *)
let next_instr r n =
  match life_of r n with
  | Some (Loading (p, _, _)) -> (
      match p with
      | PDone -> Some (0, [])
      | PFail -> Some (1, [])
      | POp (k, a, _) -> ( match (Obj.magic a : rOp) with ROn v -> Some (2, [ k; v ]) | RRead -> Some (6, [ k ]))
      | PProvide (k, _, _) -> Some (3, [ k ])
      | PSpawn ((c, _), _) -> Some (4, [ c ]))
  | _ -> None

let show_instr = function
  | Some (0, _) -> "PDone"
  | Some (2, [ k; v ]) -> Printf.sprintf "POp(k%d,+%d)" k v
  | Some (3, [ k ]) -> Printf.sprintf "PProvide(k%d)" k
  | Some (4, [ c ]) -> Printf.sprintf "PSpawn(c%d)" c
  | Some (6, [ k ]) -> Printf.sprintf "POp(k%d,read)" k
  | Some _ -> "?"
  | None -> "(not loading)"

let expect_instr r n want what =
  let got = next_instr r n in
  if got <> Some want then
    raise (Diverge ("instr", Printf.sprintf "rt %s on %s; calculus next is %s" what (id_of r n) (show_instr got)))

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
      let calc = tag r n in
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
      match (List.find_opt (fun (k', _, _) -> k' = k) snap.bs, rbinding r.gamma k) with
      | None, None -> ()
      | Some (_, o, vs), Some (o', vs') ->
          let vs' = List.sort compare vs' in
          if string_of_int o <> id_of r o' || vs <> vs' then
            raise (Diverge ("binding", Printf.sprintf "key %d: rt %d:%s, calculus %s:%s" k o (show vs) (id_of r o') (show vs')))
      | Some (_, o, _), None -> raise (Diverge ("binding", Printf.sprintf "key %d: rt bound by %d, calculus unbound" k o))
      | None, Some (o', _) -> raise (Diverge ("binding", Printf.sprintf "key %d: rt unbound, calculus bound by %s" k (id_of r o'))))
    r.keys

let event r words =
  let fib i = name_of r (int_of_string i) in
  match words with
  | [ "insert"; i; c ] ->
      let n = r.gamma.next in
      step r (RL (OInsert (int_of_string c, []))) n;
      bind r (int_of_string i) n
  | [ "refuse"; c ] ->
      if enabled r (RL (OInsert (int_of_string c, []))) then
        raise (Diverge ("insert", Printf.sprintf "rt refuses c%s; OInsert is enabled" c))
  | [ "dispose"; i; "1" ] -> let n = fib i in step r (RL (ODispose n)) n
  | [ "dispose"; _; _ ] -> ()
  | [ "restart"; i; ch ] -> (
      let n = fib i in
      let l = match r.ph n with RWait _ -> RGiveUp (n, true) | _ -> RL (ORestart n) in
      match ch with
      | "1" -> step r l n
      | _ -> if enabled r l then raise (Diverge ("restart", Printf.sprintf "rt ignores restart of %s; %s is enabled" i (show_rl l))))
  | [ "begin"; i ] -> let n = fib i in step r (RL (LBegin n)) n
  | [ "divert"; i ] -> let n = fib i in step r (RL (LDivert n)) n
  | [ "leave"; i ] -> let n = fib i in step r (RL (LLeave n)) n
  | [ "undo"; i ] -> let n = fib i in step r (RL (LUndo n)) n
  | [ "unloaded"; i ] -> let n = fib i in step r (RL (LUnloaded n)) n
  | [ "remove"; i ] -> let n = fib i in step r (RL (LRemove n)) n
  | [ "retire"; i; _ ] -> let n = fib i in step r (RL (LRetireChild n)) n
  | [ "rewind"; i; ks; how ] ->
      let n = fib i in
      (* es_rewind takes LDivert or LLeave, whichever applies; check it is the one rt took *)
      let core = if how = "divert" then LDivert n else LLeave n in
      if rstep (base r) r.gamma core = None then
        raise (Diverge ("disabled", Printf.sprintf "rt rewinds %s by %s; calculus is %s" i how (tag r n)));
      step r (RRewind (n, ints ks)) n
  | [ "done"; i ] -> let n = fib i in step r (RDone n) n
  | [ "resume"; i ] -> let n = fib i in step r (RResume n) n
  | [ "give"; i ] -> let n = fib i in step r (RGiveUp (n, false)) n
  | [ "deeper"; i; ks ] -> let n = fib i in step r (RDeeper (n, ints ks)) n
  | "step" :: i :: what -> (
      let n = fib i in
      (match what with
      | [ "done" ] -> expect_instr r n (0, []) "finishes loading"
      | [ "put"; k; v ] -> expect_instr r n (2, [ int_of_string k; int_of_string v ]) ("puts " ^ v ^ " on k" ^ k)
      | [ "provide"; k ] -> expect_instr r n (3, [ int_of_string k ]) ("provides k" ^ k)
      | [ "read"; k ] -> expect_instr r n (6, [ int_of_string k ]) ("reads k" ^ k)
      | [ "spawn"; _ ] -> ()
      | _ -> failwith ("bad step " ^ String.concat " " what));
      let m = r.gamma.next in
      step r (RL (LStep n)) n;
      match what with [ "spawn"; c ] -> bind r (int_of_string c) m | _ -> ())
  | _ -> failwith ("bad event " ^ String.concat " " words)

let show_move r (n, kind) =
  Printf.sprintf "%s:%s" (id_of r n)
    (match kind with 0 -> "lifecycle" | 1 -> "rewinding" | 2 -> "resume" | _ -> "kept-view-changed")

let () =
  let ic = open_in Sys.argv.(1) in
  let fresh () = { comps = Hashtbl.create 16; gamma = rinit; ph = rph0; name = Hashtbl.create 8; id = Hashtbl.create 8; keys = [] } in
  let r = ref (fresh ()) and id = ref "" and nev = ref 0 and verdict = ref None in
  (try
     while true do
       let line = input_line ic in
       let words = split_on ' ' line in
       match words with
       | [ "case"; i ] -> r := fresh (); id := i; nev := 0; verdict := None
       | [ "comp"; c; deps; provs; body; _rw ] ->
           Hashtbl.replace !r.comps (int_of_string c) (rcomp (ints deps) (ints provs) (prog_of body))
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
                 match rmoves (base !r) !r.gamma !r.ph with
                 | [] -> ()
                 | ms -> raise (Diverge ("not-quiet", "rt settled; calculus can still move " ^ String.concat "," (List.map (show_move !r) ms))))
             | [ "stuck" ] -> raise (Diverge ("stuck", "rt did not settle"))
             | _ -> failwith ("bad line " ^ line)
           with Diverge (kind, detail) -> verdict := Some (Printf.sprintf "diverge %d %s %s" !nev kind detail))
     done
   with End_of_file -> ());
  close_in ic
