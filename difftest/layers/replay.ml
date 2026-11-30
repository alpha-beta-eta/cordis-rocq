(* Check rt.js's layer owners against the extracted eff_val, lparties and eff_wrap (ExtractLayer.v).
   Usage: replay <answers.txt>   (the output of layers/run.mjs)

   After every step of every random run: the value target holds eff_val of the live layers (base 99),
   the conflict parties the owner reports are lparties in order, and the wrap target's chain of labels,
   outermost first, is eff_wrap. Prints the number of runs and snapshots, then the first mismatches. *)

open Layercalc

let split_on c s = List.filter (fun x -> x <> "") (String.split_on_char c s)
let ints s = if s = "-" then [] else List.map int_of_string (split_on ',' s)
let field s = match String.index_opt s '=' with Some i -> String.sub s (i + 1) (String.length s - i - 1) | None -> failwith s
let show_party (((t, _), ((p, sq), v)) : lEntry) = Printf.sprintf "%d:%d:%d:%d" t p sq v
let shows f l = match l with [] -> "-" | _ -> String.concat "," (List.map f l)

let () =
  let ic = open_in Sys.argv.(1) in
  let runs = ref 0 and snaps = ref 0 and bad = ref 0 and cid = ref "" and conflicts = ref 0 and wraps = ref 0 in
  let fail what js calc =
    incr bad;
    if !bad <= 20 then Printf.printf "case %s %s: rt %s, calculus %s\n" !cid what js calc
  in
  (try
     while true do
       match split_on ' ' (input_line ic) with
       | [ "case"; i ] -> cid := i; incr runs
       | [ "S"; k; g; p; l ] ->
           incr snaps;
           let live =
             List.map
               (fun e ->
                 match List.map int_of_string (split_on ':' e) with
                 | [ t; n; pr; sq; v ] -> ((t, n), ((pr, sq), v))
                 | _ -> failwith e)
               (if field l = "-" then [] else split_on ',' (field l))
           in
           let k = int_of_string (field k) in
           let ck = leff_val live 0 99 in
           if k <> ck then fail "knob" (string_of_int k) (string_of_int ck);
           let cp = shows show_party (lparties' live 0) in
           if cp <> "-" then incr conflicts;
           if field p <> cp then fail "parties" (field p) cp;
           let cg = leff_wrap live 1 in
           if List.length cg > 1 then incr wraps;
           if ints (field g) <> cg then fail "greet" (field g) (shows string_of_int cg)
       | [ "end" ] -> ()
       | l -> failwith ("bad line " ^ String.concat " " l)
     done
   with End_of_file -> ());
  close_in ic;
  Printf.printf "runs %d, snapshots %d (with a conflict %d, with 2+ wraps %d), mismatches %d\n" !runs !snaps !conflicts !wraps !bad
