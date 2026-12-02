(** * A nested group, concretely (docs/EXTENSIONS.md, section 2.6)

    An instance of [Ext/Nested.v] in which every hypothesis of its
    end-to-end theorems holds, with [Kb = 2], and an execution that uses
    them: a root group [R = G [G [a; b]]] whose member is itself a group;
    the inner group reconciles from [[a; b]] to [[b; c]]. The keyed diff
    issues two group inputs (detach [a], adopt [c]), each climbing to [R].

    - Components: [Leaf n], and [Grp l] for a group. A group list is
      admissible ([Adm]) when it has at most two members and depth at most
      2; the table gives an inadmissible [Grp l] an empty body. The rank is
      [2 - depth], so a group ranks below its members ([rank_ok]).
    - The service has no operations, so every hypothesis on operations
      holds trivially.
    - [ex_run]: the script runs to a quiet state with no failed fiber;
      [ex_script]: its inputs are exactly the root's insertion followed by
      [greconcile]; [ex_scratch_run]: loading [G [G [b; c]]] from scratch
      runs too.
    - [ex_complete]: [nested_complete] applied to both runs. So the
      end-to-end theorems are not vacuous. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic.
From Cordis Require Import Ext.Reconcile Ext.Nested.
Import ListNotations.

(** ** A service with no operations *)
Definition Σ0 : Service :=
  {| St := unit; st_eq := eq; st_eq_equiv := @eq_equivalence unit; Op := Empty_set; Out := unit;
     run := fun a _ _ => match a with end |}.

(** ** Components *)
Inductive T : Type := Leaf (n : nat) | Grp (l : list T).

Definition T_eq_dec : forall x y : T, {x = y} + {x <> y}.
Proof.
  fix IH 1; intros [a|l1] [b|l2].
  - destruct (Nat.eq_dec a b) as [->|ne]; [left; reflexivity | right; congruence].
  - right; discriminate.
  - right; discriminate.
  - revert l2; induction l1 as [|x r IHr]; intros [|y s].
    + left; reflexivity.
    + right; discriminate.
    + right; discriminate.
    + destruct (IH x y) as [<-|ne]; [|right; congruence].
      destruct (IHr s) as [E|ne]; [left; congruence | right; intros E'; injection E' as E1; apply ne; rewrite E1; reflexivity].
Defined.

Fixpoint depth (c : T) : nat :=
  match c with
  | Leaf _ => 0
  | Grp l => S ((fix go (l : list T) : nat := match l with [] => 0 | x :: r => Nat.max (depth x) (go r) end) l)
  end.

Lemma depth_mem l x : In x l -> depth x < depth (Grp l).
Proof.
  induction l as [|y r IH]; intros H; [destruct H|]; cbn in H |- *.
  destruct H as [<-|H]; [lia|].
  specialize (IH H); cbn in IH; lia.
Qed.

Definition adm_b (l : list T) : bool := (length l <=? 2) && (depth (Grp l) <=? 2).
Definition Adm (l : list T) : Prop := adm_b l = true.

Definition K0 := nat.

Definition prog0 (c : T) : @Component K0 Σ0 T :=
  match c with
  | Grp l => if adm_b l then mkComponent [] [] (@gbody K0 Σ0 T l) [] else mkComponent [] [] PDone []
  | Leaf _ => mkComponent [] [] PDone []
  end.

Definition rank0 (c : T) : nat := 2 - depth c.

Lemma HG0 l : Adm l -> prog0 (Grp l) = mkComponent [] [] (@gbody K0 Σ0 T l) [].
Proof. unfold Adm; intros H; cbn; rewrite H; reflexivity. Qed.

Lemma spawnin_gbody (c : T) l : @SpawnIn K0 Σ0 T c (@gbody K0 Σ0 T l) -> In c l.
Proof.
  induction l as [|x l IH]; cbn; intros H; inversion H; subst; [left; reflexivity | right; exact (IH H1)].
Qed.

Lemma rank_ok c c' : Above Σ0 prog0 c c' -> rank0 c < rank0 c'.
Proof.
  intros [(k & Hk & _)|[Hs|Hr]].
  - destruct c as [n|l]; cbn in Hk; [destruct Hk|]; destruct (adm_b l); destruct Hk.
  - destruct c as [n|l]; cbn in Hs; [inversion Hs|].
    destruct (adm_b l) eqn:E; [|inversion Hs].
    apply spawnin_gbody in Hs; pose proof (depth_mem l c' Hs).
    unfold adm_b in E; apply andb_true_iff in E as [_ E]; apply Nat.leb_le in E.
    unfold rank0; lia.
  - destruct c as [n|l]; cbn in Hr; [destruct Hr|]; destruct (adm_b l); destruct Hr.
Qed.

Lemma rank_bnd c : rank0 c <= 2.
Proof. unfold rank0; lia. Qed.

Lemma bounded0 c : Bounded Σ0 2 (body Σ0 (prog0 c)).
Proof.
  destruct c as [n|l]; cbn; [apply bd_done|].
  destruct (adm_b l) eqn:E; [|apply bd_done].
  unfold adm_b in E; apply andb_true_iff in E as [E _]; apply Nat.leb_le in E.
  destruct l as [|x [|y [|z l]]]; cbn in E |- *; try lia.
  - apply bd_done.
  - apply bd_spawn, bd_done.
  - apply bd_spawn, bd_spawn, bd_done.
Qed.

Lemma total0 c k : In k (provs Σ0 (prog0 c)) -> AllDoneProv Σ0 k (body Σ0 (prog0 c)).
Proof. destruct c as [n|l]; cbn; [intros []|]; destruct (adm_b l); intros []. Qed.

(** ** The scenario *)
Definition a := Leaf 1.
Definition b := Leaf 2.
Definition c := Leaf 3.
Definition g0 := Grp [a; b].
Definition R := Grp [g0].
Definition anc0 : list (list T * nat) := [([g0], 0)].
Definition L := [b; c].

(** The root's insertion, then the keyed diff of the inner group. *)
Definition pre : list (@GInput T) := [GIn (IIns R)].

Definition script : list (@GLabel T) :=
  [GX 0 (GIn (IIns R));
   GL (LBegin 0); GL (LStep 0); GL (LStep 0);                 (* R spawns the inner group, fiber 1 *)
   GL (LBegin 1); GL (LStep 1); GL (LStep 1); GL (LStep 1);   (* 1 spawns a (fiber 2) and b (fiber 3) *)
   GL (LBegin 2); GL (LStep 2); GL (LBegin 3); GL (LStep 3);
   GX 1 (GDet 0 anc0 0 [a; b]);                               (* detach a, retag R *)
   GL (LLeave 2); GL (LUnloaded 2); GL (LRemove 2);           (* the orphan unloads, then goes *)
   GX 1 (GAdo 0 [([Grp [b]], 0)] [b] c);                      (* adopt c, retag R again *)
   GL (LBegin 4); GL (LStep 4)].

Example ex_script : gl_ins script = pre ++ greconcile Grp T_eq_dec 0 anc0 [a; b] L.
Proof. vm_compute; reflexivity. Qed.

Local Notation grun0 := (grun Nat.eq_dec Σ0 prog0 Grp T_eq_dec adm_b).

Definition γf : @State K0 Σ0 T :=
  match grun0 (@init K0 Σ0 T) [] script with Some (γ, _) => γ | None => @init K0 Σ0 T end.

Example ex_run : grun0 (@init K0 Σ0 T) [] script = Some (γf, [0]).
Proof. vm_compute; reflexivity. Qed.

Example ex_final : quiet_b Nat.eq_dec Σ0 prog0 γf = true /\ nofail_b Σ0 γf = true.
Proof. split; vm_compute; reflexivity. Qed.

(** Loading the reconciled configuration from scratch. *)
Definition scratch_script : list (@GLabel T) :=
  [GX 0 (GIn (IIns (Grp [Grp [b; c]])));
   GL (LBegin 0); GL (LStep 0); GL (LStep 0);
   GL (LBegin 1); GL (LStep 1); GL (LStep 1); GL (LStep 1);
   GL (LBegin 2); GL (LStep 2); GL (LBegin 3); GL (LStep 3)].

Example ex_scratch_script : gl_ins scratch_script = map GIn (gscratch Grp T_eq_dec pre 0 anc0 [a; b] L).
Proof. vm_compute; reflexivity. Qed.

Definition γs : @State K0 Σ0 T :=
  match grun0 (@init K0 Σ0 T) [] scratch_script with Some (γ, _) => γ | None => @init K0 Σ0 T end.

Example ex_scratch_run : grun0 (@init K0 Σ0 T) [] scratch_script = Some (γs, [0]).
Proof. vm_compute; reflexivity. Qed.

Example ex_scratch_final : quiet_b Nat.eq_dec Σ0 prog0 γs = true /\ nofail_b Σ0 γs = true.
Proof. split; vm_compute; reflexivity. Qed.

(** ** Every hypothesis of the end-to-end theorems holds *)
Lemma Hwb0 : forall (o : Op Σ0) t, WellBehaved o t.
Proof. intros []. Qed.

Lemma HUI0 : forall (o : Op Σ0) (t : nat) (s1 s2 s1' s2' : St Σ0) (g1 g2 : St Σ0 -> St Σ0) (o1 o2 : Out Σ0),
  run o t s1 = Some (s1', g1, o1) -> run o t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ0) g1 g2.
Proof. intros []. Qed.

Lemma HTI0 : forall (o : Op Σ0) (t t' : nat) (s : St Σ0),
  match run o t s, run o t' s with
  | None, None => True
  | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ0 s1 s2 /\ o1 = o2
  | _, _ => False
  end.
Proof. intros []. Qed.

Lemma HRI0 : forall (k : K0) (o o' : Op Σ0) (ta tb : nat) (g : St Σ0 -> St Σ0), CoPair Σ0 prog0 k o o' -> ta <> tb ->
  yields (Σ := Σ0) o ta g ->
  forall x, After (CoPair Σ0 prog0 k o) o ta x -> shifted_ok (Σ := Σ0) g (run o' tb x) (run o' tb (g x)).
Proof. intros k []. Qed.

Lemma HCom0 : forall (k : K0) (o o' : Op Σ0) (ta tb : nat), CoPair Σ0 prog0 k o o' -> ta <> tb ->
  Commute (Σ := Σ0) o ta o' tb.
Proof. intros k []. Qed.

(** ** The runs, as executions *)
Lemma run_gdrun : GDRun Nat.eq_dec Σ0 prog0 Grp Adm (@init K0 Σ0 T) [] (pre ++ greconcile Grp T_eq_dec 0 anc0 [a; b] L) γf [0].
Proof. rewrite <- ex_script; exact (grun_sound Nat.eq_dec Σ0 prog0 Grp Adm T_eq_dec adm_b (fun l H => H) script (@init K0 Σ0 T) [] γf [0] ex_run). Qed.

Lemma scratch_drun : DRun Nat.eq_dec Σ0 prog0 (@init K0 Σ0 T) [] (gscratch Grp T_eq_dec pre 0 anc0 [a; b] L) γs [0].
Proof.
  apply (gdrun_drun _ _ _ Grp Adm).
  rewrite <- ex_scratch_script; exact (grun_sound Nat.eq_dec Σ0 prog0 Grp Adm T_eq_dec adm_b (fun l H => H) scratch_script (@init K0 Σ0 T) [] γs [0] ex_scratch_run).
Qed.

Lemma wf_of ins (γ : @State K0 Σ0 T) rs :
  GDRun Nat.eq_dec Σ0 prog0 Grp Adm (@init K0 Σ0 T) [] ins γ rs -> WF Nat.eq_dec Σ0 prog0 γ.
Proof.
  intros R0.
  destruct (nested_reachable Nat.eq_dec Σ0 prog0 2 Grp Adm [] [] [] HG0 bounded0 rank0 rank_ok total0
              Hwb0 HUI0 HTI0 HRI0 HCom0 ins γ rs R0) as [P _].
  exact (sinv_wf _ _ _ _ _ (p_s _ _ _ _ _ P)).
Qed.

(** ** The end-to-end theorem, applied *)
Theorem ex_complete :
  AgreeL Σ0 (slab [0] (gins pre)) (slab [0] (gscratch Grp T_eq_dec pre 0 anc0 [a; b] L)) γf γs.
Proof.
  pose proof (wf_of _ _ _ run_gdrun) as Wf.
  pose proof (wf_of _ _ _ (drun_gdrun _ _ _ Grp Adm _ _ _ _ _ scratch_drun)) as Ws.
  apply (nested_complete Nat.eq_dec Σ0 prog0 2 Grp Adm [] [] [] HG0 bounded0 rank0 2 rank_ok rank_bnd total0
           Hwb0 HUI0 HTI0 HRI0 HCom0 T_eq_dec pre 0 anc0 [a; b] L γf γs [0] [0] run_gdrun).
  - vm_compute; reflexivity.
  - exact scratch_drun.
  - exact (quiet_b_spec _ _ _ γf Wf (proj1 ex_final)).
  - exact (quiet_b_spec _ _ _ γs Ws (proj1 ex_scratch_final)).
  - exact (nofail_b_spec _ _ _ γf Wf (proj2 ex_final)).
  - exact (nofail_b_spec _ _ _ γs Ws (proj2 ex_scratch_final)).
Qed.
