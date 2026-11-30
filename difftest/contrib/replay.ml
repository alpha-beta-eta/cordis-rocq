(* Check rt.js's contribution-key derivations against the extracted resolve, parties and chain
   (ExtractContrib.v). Usage: replay <answers.txt>   (the output of contrib/run.mjs)

   For every random multiset: resolve by every reader tag of every name (absent, one with tag and
   value, or conflict with the parties in order), and the chain of every name, must agree.
   Prints the number of cases and queries, then the first mismatches. *)

open Contribcalc

let split_on c s = List.filter (fun x -> x <> "") (String.split_on_char c s)
let tv (((t, _), v) : cEntry) = Printf.sprintf "%d:%d" t v
let tvs l = match l with [] -> "-" | _ -> String.concat "," (List.map tv l)

let () =
  let ic = open_in Sys.argv.(1) in
  let prios = ref [] and es = ref [] and cases = ref 0 and queries = ref 0 and bad = ref 0 and cid = ref "" in
  let fail what js calc =
    incr bad;
    if !bad <= 20 then Printf.printf "case %s %s: rt %s, calculus %s\n" !cid what js calc
  in
  (try
     while true do
       match split_on ' ' (input_line ic) with
       | [ "case"; i; ps ] -> cid := i; prios := List.map int_of_string (split_on ',' ps); es := []; incr cases
       | [ "e"; t; p; n; v ] -> es := !es @ [ ((int_of_string t, (p = "1", int_of_string n)), int_of_string v) ]
       | "r" :: q :: p :: n :: ans ->
           incr queries;
           let q = int_of_string q and x = (p = "1", int_of_string n) in
           let calc =
             match cresolve !prios !es q x with
             | RAbsent -> "absent"
             | ROne (t, v) -> Printf.sprintf "one %d %d" t v
             | RConflict -> "conflict " ^ tvs (cparties !prios !es q x)
           in
           let js = String.concat " " ans in
           if js <> calc then fail (Printf.sprintf "resolve q=%d %s" q (String.concat " " [ p; string_of_int (snd x) ])) js calc
       | [ "c"; p; n; ch ] ->
           incr queries;
           let calc = tvs (cchain !prios !es (p = "1", int_of_string n)) in
           if ch <> calc then fail (Printf.sprintf "chain %s %s" p n) ch calc
       | [ "end" ] -> ()
       | l -> failwith ("bad line " ^ String.concat " " l)
     done
   with End_of_file -> ());
  close_in ic;
  Printf.printf "cases %d, queries %d, mismatches %d\n" !cases !queries !bad
