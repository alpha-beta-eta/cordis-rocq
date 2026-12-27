(** * The I1 check of theories/Edsl/ProvLinear.v, extracted

    [i1_errors eq prv s] lists, per key of [prv], [(k, false)] when some
    way to the end of [s] misses it and [(k, true)] when some provides it
    twice. It is polymorphic in keys, expressions and spawned plugins:
    difftest/i1/cmp.ml uses key names ([String.equal]) and reads the
    other two as [unit], which the check does not look at. difftest/i1/run.sh
    compares it with the analyzer's messages (difftest/README.md). *)

From Cordis Require Import Edsl.ProvLinear.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory "difftest/i1".
Extraction "i1.ml" i1_errors.
