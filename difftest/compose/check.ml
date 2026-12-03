(* Small languages inside their compositions (difftest/ExtractCompose.v).

   Usage: check [orchestration budget, default 3]

   For each pair (small, large) the same component library is read in both languages and the two
   steps are driven in lockstep over every interleaving: breadth first from the initial states, every
   lifecycle label of every fiber, and orchestration labels (insert, dispose, restart, reset, react)
   up to the budget. At every state each label is offered to both sides:
     - both refuse: nothing;
     - one refuses: a divergence `refuse-small` / `refuse-large`;
     - both accept: the projected states must be equal, else `state`; then go on from there.
   The projection reads every fiber (base component, parent, disposed, kind of life, error, length of
   the undo stack, next instruction and its name, view as names and pids) and every binding (name,
   owner, contributions sorted), a key (s, y) standing for the name y as in ScopedCons.v. Each class of
   divergence (kind, label, component) is reported with its count and a shortest witness. *)

open Composecalc

let sigma = _UU03a3_L

(* ------------------------------------------------------------------ *)
(* Labels *)

type lab = L of int label | React of int * int * int

let show_label = function
  | L (OInsert c) -> Printf.sprintf "insert c%d" c
  | L (ODispose n) -> Printf.sprintf "dispose #%d" n
  | L (OReset n) -> Printf.sprintf "reset #%d" n
  | L (ORestart n) -> Printf.sprintf "restart #%d" n
  | L (LBegin n) -> Printf.sprintf "begin #%d" n
  | L (LStep n) -> Printf.sprintf "step #%d" n
  | L (LDivert n) -> Printf.sprintf "divert #%d" n
  | L (LLeave n) -> Printf.sprintf "leave #%d" n
  | L (LUndo n) -> Printf.sprintf "undo #%d" n
  | L (LRetireChild n) -> Printf.sprintf "retire #%d" n
  | L (LUnloaded n) -> Printf.sprintf "unloaded #%d" n
  | L (LRemove n) -> Printf.sprintf "remove #%d" n
  | L (OReact (n, i)) -> Printf.sprintf "react #%d.%d" n i
  | React (n, i, e) -> Printf.sprintf "react #%d.%d@%d" n i e

let label_kind = function
  | L l -> List.hd (String.split_on_char ' ' (show_label (L l)))
  | React _ -> "react"

let label_fiber = function
  | L (OInsert _) -> None
  | L (ODispose n | OReset n | ORestart n | LBegin n | LStep n | LDivert n | LLeave n | LUndo n
      | LRetireChild n | LUnloaded n | LRemove n | OReact (n, _)) -> Some n
  | React (n, _, _) -> Some n

let lifecycle n = [ LBegin n; LStep n; LDivert n; LLeave n; LUndo n; LRetireChild n; LUnloaded n; LRemove n ]

(* ------------------------------------------------------------------ *)
(* Projection *)

let show_err = function EUser -> "user" | EOp -> "op" | EUnresolved -> "unres" | EConflict -> "conflict"
let opt_err = function None -> "-" | Some e -> show_err e

let life_err = function
  | Inactive z -> opt_err z
  | Unloading (_, _, z) -> opt_err z
  | _ -> "-"

let fiber_obs kname base n (f : ('k, 'c) fiber) =
  let l = life0 sigma f in
  let ins, k = next_instr l in
  let view = view_of sigma l |> List.map (fun (k, p) -> Printf.sprintf "%d=%d" (kname k) p) |> String.concat "," in
  Printf.sprintf "#%d c%d p%s d%b l%d e%s a%d i%d%s v[%s]" n (base (comp sigma f))
    (match parent sigma f with None -> "-" | Some p -> string_of_int p)
    (disposed sigma f) (life_kind l) (life_err l) (acc_len l) ins
    (match k with None -> "" | Some k -> ":" ^ string_of_int (kname k))
    view

let bind_obs y = function
  | None -> None
  | Some (o, cs) -> Some (Printf.sprintf "%d@%d[%s]" y o (String.concat "," (List.map string_of_int (List.sort compare cs))))

let max_name = 30

(* A state over core names. *)
let obs_core base (g : (int, 'c) state) =
  let fs = List.filter_map (fun n -> Option.map (fiber_obs (fun k -> k) base n) (fibers sigma g n)) (names sigma g) in
  let bs = List.filter_map (fun y -> bind_obs y (binding_of g y)) (List.init max_name (fun y -> y)) in
  String.concat " | " fs ^ " || " ^ String.concat " " bs

(* A state over keys: the binding of y is looked up at the scope of every fiber. *)
let obs_keys base (g : (int key, (int, 'c) xC) state) =
  let ns = names sigma g in
  let fs = List.filter_map (fun n -> Option.map (fiber_obs snd (fun x -> base x.base) n) (fibers sigma g n)) ns in
  let scopes = List.sort_uniq compare (List.filter_map (fun n -> Option.map (fun f -> (comp sigma f).scope0) (fibers sigma g n)) ns) in
  let bs =
    List.concat_map (fun s -> List.filter_map (fun y -> bind_obs y (binding_of g (s, y))) (List.init max_name (fun y -> y))) scopes
  in
  String.concat " | " fs ^ " || " ^ String.concat " " (List.sort compare bs)

(* ------------------------------------------------------------------ *)
(* Systems *)

type 's sys = {
  init : 's;
  step : 's -> lab -> 's option;
  obs : 's -> string;
  next : 's -> int;
  base_of : 's -> int -> int option;  (* the base component of fiber n *)
  stale : 's -> int -> bool;          (* a provider in fiber n's view is no longer visible *)
}

let stale_view g n =
  match fibers sigma g n with
  | None -> false
  | Some f -> List.exists (fun (k, p) -> visible sigma g k <> Some p) (view_of sigma (life0 sigma f))

let core_base f g n = Option.map (fun x -> f (comp sigma x)) (fibers sigma g n)
let keys_base f g n = Option.map (fun x -> f (comp sigma x).base) (fibers sigma g n)

type spec = {
  name : string;
  deps : int list;          (* required; Global in keys *)
  locals : int list;        (* keys-native only: Local *)
  opt : int list;
  privs : int list;         (* keys-native only *)
  provs : int list;         (* exported in keys *)
  prios : (int * int) list;
  absent : kProg;
  present : kProg;
  offs : int list;
  inst : int;
  root : bool;
}

let comp_ ?(deps = []) ?(locals = []) ?(opt = []) ?(privs = []) ?(provs = []) ?(prios = []) ?present ?(offs = [])
    ?(root = true) ~inst name absent =
  { name; deps; locals; opt; privs; provs; prios; absent; present = Option.value present ~default:absent; offs; inst; root }

let table (lib : spec array) f =
  let t = Array.map f lib in
  fun c -> if c < Array.length t then t.(c) else t.(0)

let kdeps s = List.map kglobal s.deps @ List.map klocal s.locals

(* Known errors planted in the large side, to check the check (COMPOSE_MUTANT):
     swap   keys x optional runs the body for the other presence
     react  keys x intersect fires the handler at the other payload
     undo   keys drop the last instruction of every body that has one after a put *)
let mutant = Option.value (Sys.getenv_opt "COMPOSE_MUTANT") ~default:""

let rec drop_last_put (p : kProg) : kProg =
  match p with
  | POp (k, a, kont) -> (
      match kont (Obj.magic ()) with
      | PDone -> PDone
      | _ -> POp (k, a, fun o -> drop_last_put (kont o)))
  | PProvide (k, s, q) -> PProvide (k, s, drop_last_put q)
  | PSpawn (c, q) -> PSpawn (c, drop_last_put q)
  | p -> p

let large_body p = if mutant = "undo" then drop_last_put p else p

let core_sys lib =
  let prog = table lib (fun s -> ccomp s.deps s.provs s.absent) in
  { init = cinit; next = (fun g -> next sigma g); obs = obs_core (fun c -> c); stale = stale_view; base_of = core_base (fun c -> c);
    step = (fun g -> function L l -> cstep prog g l | React _ -> None) }

let optional_sys lib =
  let prog = table lib (fun s -> xocomp s.deps s.opt s.provs s.absent s.present) in
  { init = xoinit; next = (fun g -> next sigma g); obs = obs_core fst; stale = stale_view; base_of = core_base fst;
    step = (fun g -> function L l -> xostep prog g l | React _ -> None) }

let intersect_sys lib =
  let prog = table lib (fun s -> ixcomp s.deps s.provs s.absent s.offs) in
  { init = ixinit; next = (fun g -> next sigma g); obs = obs_core (fun c -> c); stale = stale_view; base_of = core_base (fun c -> c);
    step = (fun g -> function L l -> ixstep prog g (ixcore l) | React (n, i, e) -> ixstep prog g (ixreact n i e)) }

let keys_sys lib =
  let prog = table lib (fun s -> kcomp (kdeps s) s.privs s.provs s.prios s.absent s.inst) in
  { init = kinit; next = (fun g -> next sigma g); obs = obs_keys (fun c -> c); stale = stale_view; base_of = keys_base (fun c -> c);
    step = (fun g -> function L l -> kkstep prog g l | React _ -> None) }

(* Keys with handlers but without KeysIntersect's [own]: a reaction runs on the table instantiated at
   its payload, every other label on the table with no handler (KeysIntersect.tableE). *)
let keys_react_sys lib =
  let at e = table lib (fun s -> kcomp (kdeps s) s.privs s.provs s.prios s.absent s.inst) in
  let tab_e e =
    let base = at e in
    fun c ->
      let x = base c in
      let s = if c < Array.length lib then lib.(c) else lib.(0) in
      { x with xreacts0 = List.map (fun off -> off + e) s.offs }
  in
  let tab_none = at 0 in
  { init = kinit; next = (fun g -> next sigma g); obs = obs_keys (fun c -> c); stale = stale_view; base_of = keys_base (fun c -> c);
    step = (fun g -> function L l -> kkstep tab_none g l | React (n, i, e) -> kkstep (tab_e e) g (OReact (n, i))) }

let keys_optional_sys lib =
  let prog = table lib (fun s ->
    let ab, pr = if mutant = "swap" then (s.present, s.absent) else (s.absent, s.present) in
    kocomp (kdeps s) s.opt s.privs s.provs s.prios (large_body ab) (large_body pr) s.inst) in
  { init = koinit; next = (fun g -> next sigma g); obs = obs_keys fst; stale = stale_view; base_of = keys_base fst;
    step = (fun g -> function L l -> kostep' prog g l | React _ -> None) }

let keys_intersect_sys lib =
  let prog = table lib (fun s -> kicomp (kdeps s) s.privs s.provs s.prios (large_body s.absent) s.offs s.inst) in
  { init = kiinit; next = (fun g -> next sigma g); obs = obs_keys (fun c -> c); stale = stale_view; base_of = keys_base (fun c -> c);
    step = (fun g -> function L l -> kistep' prog g (kicore l) | React (n, i, e) -> kistep' prog g (kireact n i (if mutant = "react" then 1 - e else e))) }

(* ------------------------------------------------------------------ *)
(* Lockstep search *)

type cls = { mutable count : int; witness : lab list; detail : string }

let check ~title ~budget (lib : spec array) (a : 'a sys) (b : 'b sys) =
  let roots = List.filter (fun c -> lib.(c).root) (List.init (Array.length lib) (fun c -> c)) in
  let handlers = List.fold_left (fun m s -> max m (List.length s.offs)) 0 (Array.to_list lib) in
  let seen = Hashtbl.create 100_000 in
  let classes = Hashtbl.create 16 in
  let order = ref [] in
  let q = Queue.create () in
  let states = ref 0 and moves = ref 0 in
  Queue.add (a.init, b.init, budget, []) q;
  Hashtbl.replace seen (a.obs a.init, budget) ();
  let component_of sa sb l =
    match l with
    | L (OInsert c) -> lib.(c).name
    | _ -> (
        let side = match Option.bind (label_fiber l) (a.base_of sa) with
          | Some c -> Some c
          | None -> Option.bind (label_fiber l) (b.base_of sb) in
        match side with
        | None -> "none"
        | Some c -> if c < Array.length lib then lib.(c).name else "c" ^ string_of_int c)
  in
  (* The three differences of ScopedCons.v, and the one of KeysOptional.v, recognised by their cause. *)
  let spec_of side s n = Option.bind (side.base_of s n) (fun c -> if c < Array.length lib then Some lib.(c) else None) in
  let present side s = List.filter_map (fun n -> Option.map (fun x -> (n, x)) (spec_of side s n)) (List.init (side.next s) (fun n -> n)) in
  let explain sa sb kind l =
    let overlap xs ys = List.exists (fun x -> List.mem x ys) xs in
    match (kind, l) with
    | "refuse-small", L (OInsert c) when List.exists (fun (_, x) -> overlap lib.(c).provs x.provs) (present a sa) ->
        Some "conflict: the core refuses a second provider of a name; keys give each its own key"
    | "refuse-large", L (OInsert c) when List.exists (fun (_, x) -> x.inst = lib.(c).inst) (present b sb) ->
        Some "taken: keys refuse an instance id in use"
    | _ -> (
        match label_fiber l with
        | Some n
          when kind = "refuse-small" && label_kind l = "begin"
               && (match Option.bind (Option.bind (fibers sigma sa n) (fun f -> parent sigma f)) (spec_of a sa) with
                   | Some p -> p.offs <> []
                   | None -> false) ->
            Some "own: a KeysIntersect reaction child chooses the exported names it did not inherit; under the keys rule it waits"
        | Some n when b.stale sb n && kind = "refuse-large" ->
            Some "displaced: keys do not step a fiber whose selection is no longer visible"
        | Some n when (match spec_of a sa n with Some x -> x.opt <> [] && not x.root | None -> false) -> (
            let x = Option.get (spec_of a sa n) in
            let parent_spec =
              Option.bind (Option.bind (fibers sigma sa n) (fun f -> parent sigma f)) (spec_of a sa) in
            match parent_spec with
            | Some p when List.for_all (fun y -> List.mem y p.opt) x.opt ->
                Some "child waits: a KeysOptional child whose inherited choice is stale waits for its parent, an Optional child re-chooses"
            | _ ->
                Some "parent undeclared: a KeysOptional child reads an optional name its parent does not declare as absent, an Optional child chooses")
        | _ -> None)
  in
  let record sa sb kind l path detail =
    let why = explain sa sb kind l in
    let key = Printf.sprintf "%s %s %s%s" kind (label_kind l) (component_of sa sb l)
        (match why with None -> "" | Some w -> "\001" ^ w) in
    match Hashtbl.find_opt classes key with
    | Some c -> c.count <- c.count + 1
    | None ->
        Hashtbl.replace classes key { count = 1; witness = List.rev (l :: path); detail };
        order := key :: !order
  in
  while not (Queue.is_empty q) do
    let sa, sb, k, path = Queue.pop q in
    incr states;
    let ns = List.init (max (a.next sa) (b.next sb)) (fun n -> n) in
    let life = List.concat_map (fun n -> List.map (fun l -> (L l, false)) (lifecycle n)) ns in
    let orch =
      if k = 0 then []
      else
        List.map (fun c -> (L (OInsert c), true)) roots
        @ List.concat_map (fun n -> [ (L (ODispose n), true); (L (ORestart n), true); (L (OReset n), true) ]) ns
        @ List.concat_map
            (fun n -> List.concat_map (fun i -> [ (React (n, i, 0), true); (React (n, i, 1), true) ]) (List.init handlers (fun i -> i)))
            ns
    in
    List.iter
      (fun (l, costs) ->
        match (a.step sa l, b.step sb l) with
        | None, None -> ()
        | Some _, None -> incr moves; record sa sb "refuse-large" l path ""
        | None, Some _ -> incr moves; record sa sb "refuse-small" l path ""
        | Some sa', Some sb' ->
            incr moves;
            let oa = a.obs sa' and ob = b.obs sb' in
            if oa <> ob then record sa sb "state" l path (Printf.sprintf "small: %s\n      large: %s" oa ob)
            else
              let k' = if costs then k - 1 else k in
              let key = (oa, k') in
              if not (Hashtbl.mem seen key) then (
                Hashtbl.replace seen key ();
                Queue.add (sa', sb', k', l :: path) q))
      (life @ orch)
  done;
  let keys = List.rev !order in
  let split key = match String.index_opt key '\001' with
    | None -> (key, None)
    | Some i -> (String.sub key 0 i, Some (String.sub key (i + 1) (String.length key - i - 1))) in
  let unexplained = List.filter (fun k -> snd (split k) = None) keys in
  let explained = List.filter (fun k -> snd (split k) <> None) keys in
  let total ks = List.fold_left (fun s k -> s + (Hashtbl.find classes k).count) 0 ks in
  Printf.printf "## %s\n\n%d states, %d moves offered to both sides; unexplained: %d (%d classes), explained: %d.\n\n"
    title !states !moves (total unexplained) (List.length unexplained) (total explained);
  List.iter
    (fun key ->
      let c = Hashtbl.find classes key in
      Printf.printf "- **unexplained** `%s` x%d: %s\n" key c.count (String.concat ", " (List.map show_label c.witness));
      if c.detail <> "" then Printf.printf "      %s\n" c.detail)
    unexplained;
  let reasons = List.sort_uniq compare (List.filter_map (fun k -> snd (split k)) explained) in
  List.iter
    (fun r ->
      let ks = List.filter (fun k -> snd (split k) = Some r) explained in
      let shortest = List.fold_left (fun best k ->
        let c = Hashtbl.find classes k in
        match best with Some b when List.length b.witness <= List.length c.witness -> best | _ -> Some c) None ks in
      Printf.printf "- %s: x%d in %d classes (%s); e.g. %s\n" r (total ks) (List.length ks)
        (String.concat ", " (List.map (fun k -> "`" ^ fst (split k) ^ "`") ks))
        (match shortest with Some c -> String.concat ", " (List.map show_label c.witness) | None -> ""))
    reasons;
  print_newline ();
  total unexplained

(* ------------------------------------------------------------------ *)
(* Libraries *)

let ( @@> ) f p = f p
let seq is = List.fold_right (fun f p -> f p) is kdone
let put k v = kput k v
let provide k = kprovide k
let spawn c = kspawn c
let fail_ _ = kfail

(* The core library (difftest/cordis/gen.mjs, cut down), names 0 and 1. *)
let core_lib =
  [|
    comp_ "P" ~provs:[ 0 ] ~inst:0 (seq [ provide 0 ]);
    comp_ "C" ~deps:[ 0 ] ~inst:1 (seq [ put 0 5 ]);
    comp_ "C2" ~deps:[ 0 ] ~inst:2 (seq [ put 0 6; put 0 7 ]);
    comp_ "F" ~deps:[ 0 ] ~inst:3 (put 0 8 kfail);
    comp_ "Pw" ~provs:[ 0 ] ~inst:4 (seq [ provide 0; put 0 9 ]);
    comp_ "Q" ~deps:[ 0 ] ~provs:[ 1 ] ~inst:5 (seq [ provide 1 ]);
    comp_ "R" ~deps:[ 1 ] ~inst:6 (seq [ put 1 3 ]);
    comp_ "Sp" ~deps:[ 0 ] ~inst:7 (seq [ put 0 1; spawn 8; put 0 2 ]);
    comp_ "Ch" ~deps:[ 0 ] ~inst:8 ~root:false (seq [ put 0 4 ]);
  |]

(* Optional dependencies, on name 0 provided by P / Pw. *)
let optional_lib =
  [|
    comp_ "P" ~provs:[ 0 ] ~inst:0 (seq [ provide 0 ]);
    comp_ "Pw" ~provs:[ 0 ] ~inst:1 (seq [ provide 0; put 0 9 ]);
    comp_ "O" ~opt:[ 0 ] ~inst:2 kdone ~present:(seq [ put 0 5 ]);
    comp_ "Q1" ~provs:[ 1 ] ~inst:3 (seq [ provide 1 ]);
    comp_ "O2" ~deps:[ 1 ] ~opt:[ 0 ] ~inst:4 (seq [ put 1 1 ]) ~present:(seq [ put 0 2; put 1 3 ]);
    comp_ "Po" ~opt:[ 0 ] ~inst:5 kdone ~present:(seq [ spawn 6 ]);
    comp_ "Qo" ~opt:[ 0 ] ~inst:6 ~root:false (seq [ put 1 7 ]) ~present:(seq [ put 0 7 ]);
    comp_ "Pn" ~inst:7 (seq [ spawn 6 ]);
  |]

(* Intersection lifetimes: agents provide their entries 10 + e, W's handler at e is component 20 + e. *)
let intersect_lib =
  [|
    comp_ "A0" ~provs:[ 10 ] ~inst:0 (seq [ provide 10 ]);
    comp_ "A1" ~provs:[ 11 ] ~inst:1 (seq [ provide 11; put 11 2 ]);
    comp_ "W" ~inst:2 kdone ~offs:[ 20 ];
    comp_ "Q" ~deps:[ 11 ] ~inst:3 (seq [ put 11 4 ]);
  |]

let intersect_lib =
  let pad = Array.init 22 (fun i ->
    if i < Array.length intersect_lib then intersect_lib.(i)
    else if i = 20 then comp_ "W@0" ~deps:[ 10 ] ~inst:20 ~root:false (seq [ put 10 3 ])
    else if i = 21 then comp_ "W@1" ~deps:[ 11 ] ~inst:21 ~root:false (seq [ put 11 3 ])
    else comp_ ("pad" ^ string_of_int i) ~inst:i ~root:false kdone) in
  pad

(* A keys library: private names, Local dependencies, exported names with priorities. *)
let keys_lib =
  [|
    comp_ "V" ~privs:[ 2 ] ~inst:0 (seq [ provide 2; spawn 1 ]);
    comp_ "K" ~locals:[ 2 ] ~inst:1 ~root:false (seq [ put 2 1 ]);
    comp_ "H" ~provs:[ 3 ] ~prios:[ (3, 1) ] ~inst:2 (seq [ provide 3 ]);
    comp_ "M" ~provs:[ 3 ] ~prios:[ (3, 2) ] ~inst:3 (seq [ provide 3 ]);
    comp_ "Cg" ~deps:[ 3 ] ~inst:4 (seq [ put 3 5 ]);
    comp_ "PS" ~deps:[ 3 ] ~inst:5 (seq [ spawn 6 ]);
    comp_ "KS" ~deps:[ 3 ] ~inst:6 ~root:false (seq [ put 3 6 ]);
    comp_ "D" ~provs:[ 3 ] ~prios:[ (3, 1) ] ~inst:2 (seq [ provide 3 ]);
  |]

(* Keys with handlers: Wd declares agent 0's entry, so its reaction child at 0 inherits the selection
   and the one at 1 does not. *)
let keys_react_lib =
  let base =
    [|
      comp_ "A0" ~provs:[ 10 ] ~inst:0 (seq [ provide 10 ]);
      comp_ "A1" ~provs:[ 11 ] ~inst:1 (seq [ provide 11 ]);
      comp_ "Wd" ~deps:[ 10 ] ~inst:2 kdone ~offs:[ 20 ];
    |]
  in
  Array.init 22 (fun i ->
    if i < Array.length base then base.(i)
    else if i = 20 then comp_ "Wd@0" ~deps:[ 10 ] ~inst:20 ~root:false (seq [ put 10 3 ])
    else if i = 21 then comp_ "Wd@1" ~deps:[ 11 ] ~inst:21 ~root:false (seq [ put 11 3 ])
    else comp_ ("pad" ^ string_of_int i) ~inst:i ~root:false kdone)

let () =
  let budget = if Array.length Sys.argv > 1 then int_of_string Sys.argv.(1) else 3 in
  Printf.printf "# Small languages inside their compositions (budget %d%s)\n\n" budget
    (if mutant = "" then "" else ", mutant " ^ mutant);
  let runs =
    [ (fun () -> check ~title:"core in keys (kstep)" ~budget core_lib (core_sys core_lib) (keys_sys core_lib));
      (fun () -> check ~title:"core in keys x optional (kostep)" ~budget core_lib (core_sys core_lib)
                   (keys_optional_sys core_lib));
      (fun () -> check ~title:"core in keys x intersect (kistep)" ~budget core_lib (core_sys core_lib)
                   (keys_intersect_sys core_lib));
      (fun () -> check ~title:"keys in keys x optional (kostep)" ~budget keys_lib (keys_sys keys_lib)
                   (keys_optional_sys keys_lib));
      (fun () -> check ~title:"keys in keys x intersect (kistep), no handlers" ~budget keys_lib (keys_sys keys_lib)
                   (keys_intersect_sys keys_lib));
      (fun () -> check ~title:"keys with handlers in keys x intersect (kistep)" ~budget keys_react_lib
                   (keys_react_sys keys_react_lib) (keys_intersect_sys keys_react_lib));
      (fun () -> check ~title:"optional in keys x optional (kostep)" ~budget optional_lib (optional_sys optional_lib)
                   (keys_optional_sys optional_lib));
      (fun () -> check ~title:"intersect in keys x intersect (kistep)" ~budget intersect_lib
                   (intersect_sys intersect_lib) (keys_intersect_sys intersect_lib)) ]
  in
  let n = List.fold_left (fun s f -> s + f ()) 0 runs in
  Printf.printf "Unexplained divergences in all: %d.\n" n;
  exit (if n = 0 then 0 else 1)
