(* Replay rt.js runs with local catch on the executable CStep of
   ExtractCatch.v (theories/Ext/Catch.v), one rule per rt step.

   Usage: replay <trace.txt>   (the output of catch/run.mjs)

     insert i c      OInsert (c,[])     refuse c      OInsert disabled
     dispose i 1     ODispose n              restart i 1   ORestart n
     begin i         cs_home (when n's component has a handler taken), then LBegin n
     divert leave undo unloaded remove retire step   the core label (step i spawn m: the child is m)
     catch i j       cs_catch at choice point j
     reset i         OReset n (rt clears the error of a failed fiber whose view changed)

   The rule must apply; afterwards every fiber's lifecycle state, disposed
   flag, and every binding's owner and contributions must agree with rt's
   snapshot. A put, read, provide, fail or finish must be the next
   instruction of the calculus program: after a catch that program is the
   one cwalk computed from the kept items along the handler's component.
   Where rt settles, the calculus must have no lifecycle label left.

   Output, one line per case:  <id> ok  |  <id> diverge <event#> <kind> <detail> *)

open Calculus

exception Diverge of string * string

let split_on c s = List.filter (fun x -> x <> "") (String.split_on_char c s)
let ints s = if s = "-" then [] else List.map int_of_string (split_on ',' s)

(* body: op.k.v read.k provide.k spawn.c fail try.j ; body ; else ; handler ; end *)
let prog_of (s : string) : tProg =
  let rec seq ws =
    match ws with
    | [] -> (TDone, [])
    | ("else" | "end") :: _ -> (TDone, ws)
    | w :: rest -> (
        match split_on '.' w with
        | [ "op"; k; v ] -> let p, r = seq rest in (TPut (int_of_string k, int_of_string v, p), r)
        | [ "read"; k ] -> let p, r = seq rest in (TRead (int_of_string k, p), r)
        | [ "provide"; k ] -> let p, r = seq rest in (TProvide (int_of_string k, p), r)
        | [ "spawn"; c ] -> let p, r = seq rest in (TSpawn (int_of_string c, p), r)
        | [ "fail" ] -> let _, r = seq rest in (TFail, r)
        | [ "try"; j ] -> (
            let b, r1 = seq rest in
            match r1 with
            | "else" :: r1 -> (
                let h, r2 = seq r1 in
                match r2 with
                | "end" :: r2 -> let p, r = seq r2 in (TTry (int_of_string j, b, h, p), r)
                | _ -> failwith "try without end")
            | _ -> failwith "try without else")
        | _ -> failwith ("bad instruction " ^ w))
  in
  if s = "-" then TDone else fst (seq (split_on ';' s))

type rs = {
  comps : (int, base) Hashtbl.t;
  mutable gamma : rState;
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
  match life_of r n with
  | None -> "DISPOSED"
  | Some (Inactive None) -> "PENDING"
  | Some (Inactive (Some _)) -> "FAILED"
  | Some (Loading _) -> "LOADING"
  | Some (Active _) -> "ACTIVE"
  | Some (Unloading _) -> "UNLOADING"

let show_cl = function
  | CL l -> (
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
  | CCatch (n, j) -> Printf.sprintf "Catch(%d,%d)" n j
  | CHome n -> Printf.sprintf "Home(%d)" n

let enabled r l = ccatch (base r) r.gamma l <> None

let step r l n =
  match ccatch (base r) r.gamma l with
  | Some g -> r.gamma <- g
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
      raise (Diverge ("disabled", Printf.sprintf "%s; calculus is %s%s" (show_cl l) (tag r n) extra))

(* the next instruction of n's program: (0, []) done, (1, []) fail, (2, [k; v]) put, (3, [k]) provide, (4, [c]) spawn,
   (6, [k]) read *)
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
  | Some (1, _) -> "PFail"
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
      match (List.find_opt (fun (k', _, _) -> k' = k) snap.bs, cbinding r.gamma k) with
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
      step r (CL (OInsert (int_of_string c, []))) n;
      bind r (int_of_string i) n
  | [ "refuse"; c ] ->
      if enabled r (CL (OInsert (int_of_string c, []))) then
        raise (Diverge ("insert", Printf.sprintf "rt refuses c%s; OInsert is enabled" c))
  | [ "dispose"; i; "1" ] -> let n = fib i in step r (CL (ODispose n)) n
  | [ "dispose"; _; _ ] -> ()
  | [ "restart"; i; ch ] -> (
      let n = fib i in
      let l = CL (ORestart n) in
      match ch with
      | "1" -> step r l n
      | _ -> if enabled r l then raise (Diverge ("restart", Printf.sprintf "rt ignores restart of %s; %s is enabled" i (show_cl l))))
  | [ "begin"; i ] ->
      let n = fib i in
      (match fiber r n with Some f when snd f.comp <> [] -> step r (CHome n) n | _ -> ());
      step r (CL (LBegin n)) n
  | [ "reset"; i ] -> let n = fib i in step r (CL (OReset n)) n
  | [ "divert"; i ] -> let n = fib i in step r (CL (LDivert n)) n
  | [ "leave"; i ] -> let n = fib i in step r (CL (LLeave n)) n
  | [ "undo"; i ] -> let n = fib i in step r (CL (LUndo n)) n
  | [ "unloaded"; i ] -> let n = fib i in step r (CL (LUnloaded n)) n
  | [ "remove"; i ] -> let n = fib i in step r (CL (LRemove n)) n
  | [ "retire"; i; _ ] -> let n = fib i in step r (CL (LRetireChild n)) n
  | [ "catch"; i; j ] -> let n = fib i in step r (CCatch (n, int_of_string j)) n
  | "step" :: i :: what ->
      let n = fib i in
      (match what with
      | [ "done" ] -> expect_instr r n (0, []) "finishes loading"
      | [ "fail" ] -> expect_instr r n (1, []) "fails"
      | [ "put"; k; v ] -> expect_instr r n (2, [ int_of_string k; int_of_string v ]) ("puts " ^ v ^ " on k" ^ k)
      | [ "provide"; k ] -> expect_instr r n (3, [ int_of_string k ]) ("provides k" ^ k)
      | [ "read"; k ] -> expect_instr r n (6, [ int_of_string k ]) ("reads k" ^ k)
      | [ "spawn"; _; c ] -> expect_instr r n (4, [ int_of_string c ]) ("spawns c" ^ c)
      | _ -> failwith ("bad step " ^ String.concat " " what));
      let m = r.gamma.next in
      step r (CL (LStep n)) n;
      (match what with [ "spawn"; i'; _ ] -> bind r (int_of_string i') m | _ -> ())
  | _ -> failwith ("bad event " ^ String.concat " " words)

let () =
  let ic = open_in Sys.argv.(1) in
  let fresh () = { comps = Hashtbl.create 16; gamma = cinit; name = Hashtbl.create 8; id = Hashtbl.create 8; keys = [] } in
  let r = ref (fresh ()) and id = ref "" and nev = ref 0 and verdict = ref None in
  (try
     while true do
       let line = input_line ic in
       let words = split_on ' ' line in
       match words with
       | [ "case"; i ] -> r := fresh (); id := i; nev := 0; verdict := None
       | [ "comp"; c; deps; provs; body ] ->
           Hashtbl.replace !r.comps (int_of_string c) { bdeps = ints deps; bprovs = ints provs; bbody = prog_of body }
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
                 match cmoves (base !r) !r.gamma with
                 | [] -> ()
                 | ms -> raise (Diverge ("not-quiet", "rt settled; calculus can still move " ^ String.concat "," (List.map (id_of !r) ms))))
             | [ "stuck" ] -> raise (Diverge ("stuck", "rt did not settle"))
             | _ -> failwith ("bad line " ^ line)
           with Diverge (kind, detail) -> verdict := Some (Printf.sprintf "diverge %d %s %s" !nev kind detail))
     done
   with End_of_file -> ());
  close_in ic
