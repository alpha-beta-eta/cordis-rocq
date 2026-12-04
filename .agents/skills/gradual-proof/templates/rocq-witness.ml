open Stage

let rec to_int = function O -> 0 | S n -> 1 + to_int n

let () =
  if to_int witness <> 1 then failwith "wrong witness result";
  let one = step initial Add in
  if to_int one.count <> 1 then failwith "Add did not increment";
  let cleared = step one Clear in
  if to_int cleared.count <> 0 then failwith "Clear did not reset";
  let final = run [Add; Add; Clear; Add] initial in
  if to_int final.count <> 1 then failwith "wrong trace result";
  print_endline "Rocq extracted witness: passed"
