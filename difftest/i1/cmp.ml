(* cmp.ml: I1 对拍的形式一侧. 读 ana.rkt 写的行 (case 名字 (提供的键 ...) (分析器的结论 ...) AST),
   把 AST 的程序体读成 ProvLinear.v 的 Stmt, 跑抽取的 i1_errors, 与分析器的结论比较.
   每行输出 "ok 名字" 或 "diverge 名字 formal=... analyzer=...", 最后一行是计数. *)

type sx = Atom of string | Str of string | List of sx list

let parse (s : string) : sx =
  let n = String.length s in
  let i = ref 0 in
  let rec skip () = if !i < n && (s.[!i] = ' ' || s.[!i] = '\n' || s.[!i] = '\t' || s.[!i] = '\r') then (incr i; skip ()) in
  let rec go () =
    skip ();
    if s.[!i] = '(' then begin
      incr i;
      let rec items acc = skip (); if s.[!i] = ')' then (incr i; List (List.rev acc)) else items (go () :: acc) in
      items []
    end else if s.[!i] = '"' then begin
      incr i;
      let b = Buffer.create 16 in
      let rec str () =
        match s.[!i] with
        | '"' -> incr i
        | '\\' -> Buffer.add_char b s.[!i + 1]; i := !i + 2; str ()
        | c -> Buffer.add_char b c; incr i; str () in
      str (); Str (Buffer.contents b)
    end else begin
      let j = !i in
      while !i < n && not (List.mem s.[!i] [' '; '('; ')'; '\n'; '\t'; '\r']) do incr i done;
      Atom (String.sub s j (!i - j))
    end in
  go ()

open I1

let str = function Str s -> s | x -> failwith "expected a string"
let last l = List.nth l (List.length l - 1)

(* I1_MUTANT=loop-once|try-body|par-first|if-then: 故意读错一种结构 (对拍的自检, 应当出现分歧) *)
let mutant = try Sys.getenv "I1_MUTANT" with Not_found -> ""

(* 表达式与 spawn 的插件不进检查: 都读成 () *)
let rec stmt (x : sx) : (string, unit, unit) stmt =
  match x with
  | List (Atom h :: a) ->
    (match h, a with
     | "done", [] -> SDone
     | "fail", _ -> SFail
     | "read", [k; _; b] -> SRead (RKey (str k), stmt b)
     | "read?", [k; _; b] -> SRead (ROpt (str k), stmt b)
     | ("ext" | "observe"), [_; _; b] -> SRead (RExt (), stmt b)
     | "resource", [_; _; _; b] -> SRead (RExt (), stmt b)
     | "entry", [_; b] -> SRead (RLoc true, stmt b)
     | "data", [_; b] -> SRead (RLoc false, stmt b)
     | "put", [k; _; p] -> SPut (str k, (), stmt p)
     | "provide", [k; _; p] -> SProv (str k, (), stmt p)
     | ("spawn" | "mount"), [_; p] -> SSpawn ((), stmt p)
     | "emit", [_; _; p] -> SEff ((), stmt p)
     | "update-data", [_; p] -> SEff ((), stmt p)
     | "on", [_; _; h; rest] | "on", [_; _; _; h; rest] -> SOn (stmt h, stmt rest)
     | "each", [_; _; h; rest] -> SOn (stmt h, stmt rest)
     | "if", [_; a; _] when mutant = "if-then" -> stmt a
     | "if", [_; a; b] -> SIf ((), stmt a, stmt b)
     | "seq", [a; b] -> SSeq (stmt a, stmt b)
     | "try", [a; _] when mutant = "try-body" -> stmt a
     | "try", [a; b] -> STry (stmt a, stmt b)
     | "loop", [_; Atom n; _; b] when mutant = "loop-once" -> SLoop ((), min 1 (int_of_string n), stmt b)
     | "loop", [_; Atom n; _; b] -> SLoop ((), int_of_string n, stmt b)
     | "par", b :: _ when mutant = "par-first" -> stmt b
     | "par", bs -> SPar (List.map stmt bs)
     | "await", [k; _; b] -> SAwait (str k, stmt b)
     | _ -> failwith ("unknown statement " ^ h))
  | _ -> failwith "bad statement"

let show l = "(" ^ String.concat " " l ^ ")"

let () =
  let ok = ref 0 and bad = ref 0 in
  (try
     while true do
       let line = input_line stdin in
       if String.trim line <> "" then
         match parse line with
         | List [Atom "case"; Str name; List prv; List ana; List ast] ->
           let prv = List.map str prv in
           let formal =
             List.sort compare
               (List.map (fun (k, twice) -> "(" ^ "\"" ^ k ^ "\" " ^ (if twice then "twice" else "miss") ^ ")")
                  (i1_errors String.equal prv (stmt (last ast)))) in
           let analyzer =
             List.sort compare
               (List.map (function List [Str k; Atom t] -> "(\"" ^ k ^ "\" " ^ t ^ ")" | _ -> failwith "verdict") ana) in
           if formal = analyzer then (Stdlib.incr ok; Printf.printf "ok %s %s\n" name (show formal))
           else (Stdlib.incr bad; Printf.printf "diverge %s formal=%s analyzer=%s\n" name (show formal) (show analyzer))
         | _ -> failwith ("bad case line: " ^ String.sub line 0 (min 80 (String.length line)))
     done
   with End_of_file -> ());
  Printf.printf "cases: %d, agree: %d, diverge: %d\n" (!ok + !bad) !ok !bad;
  exit (if !bad = 0 then 0 else 1)
