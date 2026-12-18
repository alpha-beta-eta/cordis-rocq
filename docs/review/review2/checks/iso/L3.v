From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus Progress LiveLoc ClosureProj.

(* eventually_settled 的封闭条件(Hdep、Hkid、Hup)合起来:任何一条 Above 边,
   只要一端在 U 中,另一端也在 U 中。即 U 与 U 外之间没有依赖边、没有 spawn 边,
   U 是一个自成一体的子系统,只与外部共享名字计数器。 *)
Section S.
  Context {K : Type} (Σ : Service) {C : Type} (prog : C -> @Component K Σ C) (ub : C -> bool).
  Hypothesis Hdep : forall c c' k, ub c = true -> In k (deps Σ (prog c)) -> In k (provs Σ (prog c')) -> ub c' = true.
  Hypothesis Hkid : forall c c', Spawns Σ prog c c' -> ub c = ub c'.
  Hypothesis Hup : forall c c', ub c = true -> Above Σ prog c c' -> ub c' = true.

  Lemma no_cross_edge c c' : Above Σ prog c c' -> ub c = ub c'.
  Proof.
    intros HA.
    destruct (ub c) eqn:E.
    - symmetry; exact (Hup c c' E HA).
    - destruct (ub c') eqn:E'; [|reflexivity].
      destruct HA as [(k & Hp & Hd)|Sp].
      + rewrite (Hdep c' c k E' Hd Hp) in E; discriminate.
      + rewrite (Hkid c c' Sp), E' in E; discriminate.
  Qed.
End S.
Print Assumptions no_cross_edge.
