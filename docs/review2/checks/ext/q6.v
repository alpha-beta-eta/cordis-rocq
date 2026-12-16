From Stdlib Require Import List.
From Cordis Require Import Calculus Confluence Ext.Nested.
Import ListNotations.
Lemma no_adp_gbody {K : Type} (Σ : Service.Service) {C : Type} (k : K) (l : list C) :
  ~ AllDoneProv Σ k (@gbody K Σ C l).
Proof. induction l as [|c l IH]; cbn; intros H; inversion H; subst; auto. Qed.
(* With HG and Total, a group family that has one admissible list cannot provide any key. *)
Lemma gprovs_forced_empty {K : Type} (Σ : Service.Service) {C : Type} (prog : C -> @Component K Σ C)
  (G : list C -> C) (Adm : list C -> Prop) gdeps gprovs greacts
  (HG : forall l, Adm l -> prog (G l) = mkComponent gdeps gprovs (@gbody K Σ C l) greacts)
  (Total : forall c k, In k (provs Σ (prog c)) -> AllDoneProv Σ k (body Σ (prog c)))
  l (Hl : Adm l) : gprovs = [].
Proof.
  destruct gprovs as [|k ks]; [reflexivity|exfalso].
  pose proof (Total (G l) k) as T; rewrite (HG l Hl) in T; cbn in T.
  exact (no_adp_gbody Σ k l (T (or_introl eq_refl))).
Qed.
Print Assumptions gprovs_forced_empty.
