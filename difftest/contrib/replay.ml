(* Check rt.js's contribution-key derivations against the extracted resolve, parties and chain
   (ExtractContrib.v). Usage: replay <answers.txt>   (the output of contrib/run.mjs)

   For every random multiset: resolve by every reader tag of every name (absent, one with tag and
   value, or conflict with the parties in order), and the chain of every name, must agree.
   Prints the number of cases and queries, then the first mismatches.

   With CONTRIB_GUARDS=1 the case line carries a guard per value (prefix: T | h<pub><n> | !g | &gg | |gg)
   and the answers are checked against cgresolve, cgparties and cgchain (ContribGuard.v); a case whose
   guards are all T is checked against both. *)

open Contribcalc

let split_on c s = List.filter (fun x -> x <> "") (String.split_on_char c s)
let tv (((t, _), v) : cEntry) = Printf.sprintf "%d:%d" t v
let tvs l = match l with [] -> "-" | _ -> String.concat "," (List.map tv l)

let parse_guard (s : string) : cName guard =
  let rec go i =
    match s.[i] with
    | 'T' -> (GTrue, i + 1)
    | 'h' -> (GHas (s.[i + 1] = '1', Char.code s.[i + 2] - 48), i + 3)
    | '!' -> let g, j = go (i + 1) in (GNot g, j)
    | '&' -> let a, j = go (i + 1) in let b, k = go j in (GAnd (a, b), k)
    | '|' -> let a, j = go (i + 1) in let b, k = go j in (GOr (a, b), k)
    | c -> failwith (Printf.sprintf "bad guard %s at %c" s c)
  in
  let g, j = go 0 in
  if j <> String.length s then failwith ("trailing guard " ^ s);
  g

let () =
  let ic = open_in Sys.argv.(1) in
  let guards = ref [] and plain = ref true in
  let prios = ref [] and es = ref [] and cases = ref 0 and queries = ref 0 and bad = ref 0 and cid = ref "" in
  let fail what js calc =
    incr bad;
    if !bad <= 20 then Printf.printf "case %s %s: rt %s, calculus %s\n" !cid what js calc
  in
  (try
     while true do
       match split_on ' ' (input_line ic) with
       | [ "case"; i; ps ] -> cid := i; prios := List.map int_of_string (split_on ',' ps); es := []; incr cases;
           guards := []; plain := true
       | [ "case"; i; ps; gs ] -> cid := i; prios := List.map int_of_string (split_on ',' ps); es := []; incr cases;
           let gl = split_on ',' gs in
           guards := List.map parse_guard gl; plain := List.for_all (fun g -> g = "T") gl
       | [ "e"; t; p; n; v ] -> es := !es @ [ ((int_of_string t, (p = "1", int_of_string n)), int_of_string v) ]
       | "r" :: q :: p :: n :: ans ->
           incr queries;
           let q = int_of_string q and x = (p = "1", int_of_string n) in
           let show r ps = match r with
             | RAbsent -> "absent"
             | ROne (t, v) -> Printf.sprintf "one %d %d" t v
             | RConflict -> "conflict " ^ tvs ps
           in
           let js = String.concat " " ans in
           let where = Printf.sprintf "resolve q=%d %s" q (String.concat " " [ p; string_of_int (snd x) ]) in
           if !plain then begin
             let calc = show (cresolve !prios !es q x) (cparties !prios !es q x) in
             if js <> calc then fail where js calc
           end;
           if !guards <> [] then begin
             let calc = match cgresolve !guards !prios !es q x with
               | GUnstrat -> "unstratified"
               | GOk r -> show r (cgparties !guards !prios !es q x)
             in
             if js <> calc then fail ("guarded " ^ where) js calc
           end
       | [ "c"; p; n; ch ] ->
           incr queries;
           let x = (p = "1", int_of_string n) in
           if !plain then begin
             let calc = tvs (cchain !prios !es x) in
             if ch <> calc then fail (Printf.sprintf "chain %s %s" p n) ch calc
           end;
           if !guards <> [] then begin
             let calc = tvs (cgchain !guards !prios !es x) in
             if ch <> calc then fail (Printf.sprintf "guarded chain %s %s" p n) ch calc
           end
       | [ "end" ] -> ()
       | l -> failwith ("bad line " ^ String.concat " " l)
     done
   with End_of_file -> ());
  close_in ic;
  Printf.printf "cases %d, queries %d, mismatches %d\n" !cases !queries !bad
