------------------------------ MODULE Tables ------------------------------
(* The component table the models are checked on: A provides k1; B declares
   k1 and provides k2; C declares k1 and k2. Every key has a provider and a
   dependent; C depends on both, so a change of A reaches C twice. *)
MComp == {"A", "B", "C"}
MKeys == {"k1", "k2"}
MProv == [c \in MComp |-> CASE c = "A" -> <<"k1">> [] c = "B" -> <<"k2">> [] OTHER -> <<>>]
MDep == [c \in MComp |-> CASE c = "A" -> <<>> [] c = "B" -> <<"k1">> [] OTHER -> <<"k1", "k2">>]
=============================================================================
