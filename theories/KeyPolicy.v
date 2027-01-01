(** * Operations open to others: a policy on each key

    Integrity ([Integrity.v]) says who may change a key; this file says
    how. A policy [A : K -> Op -> Prop] names the operations of each key
    that components other than its provider may perform; the provider
    keeps them all. No rule of the calculus changes: [Policed] is a
    condition on component bodies. See docs/properties/INTEGRITY.md §3.

    The idea is the public transitions of Devriese, Birkedal and Piessens
    (EuroS&P 2016): what others have the authority to do to an object is a
    relation smaller than what its owner may do. Here it has to contain
    the undo of an open operation besides the operation ([OpenMove]),
    since others may unload.

    - [outsider_step], [outsider_run]: while the provider takes no step,
      the key stays bound, under the same pid and owner, and its state
      moves only along open moves.
    - [outsiders_keep]: so what open moves keep, outsiders keep.
    - [outsiders_keep_item]: the same for a fact that only the undo of one
      operation would break: the other fibers never run that undo. *)

From Stdlib Require Import List PeanoNat Bool Lia Relations.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Integrity.
Import ListNotations.

Section KeyPolicy.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation IInv := (IInv K_eq_dec Σ prog).

  Variable A : K -> Op Σ -> Prop.

  (** A component performs only open operations at keys it does not
      provide. *)
  Definition Policed (c : C) : Prop :=
    forall k a, OpAt Σ k a (body Σ (prog c)) ->
      kmem K_eq_dec k (provs Σ (prog c)) = false -> A k a.

  (** An open operation, or an undo one may yield, under a token in [T]. *)
  Inductive OpenMove (T : nat -> Prop) (k : K) (s : St Σ) : St Σ -> Prop :=
  | om_op a t s' g o : T t -> A k a -> run a t s = Some (s', g, o) -> OpenMove T k s s'
  | om_undo a t g : T t -> A k a -> yields a t g -> OpenMove T k s (g s).

  Hypothesis HA : forall c, Policed c.

  (** A token no other fiber's undo items carry, and not a future one. *)
  Definition foreign_to (γ : State) (n : nat) (t : nat) : Prop :=
    t < next γ -> exists f k p g, fibers γ n = Some f /\ In (UOp Σ k p t g) (acc_of (life f)).

  Lemma outsider_step_tok γ γ' ℓ k b :
    IInv γ -> step γ ℓ = Some γ' -> binds γ k = Some b -> subject ℓ <> Some (owner b) ->
    exists b', binds γ' k = Some b' /\ pid b' = pid b /\ owner b' = owner b /\
      (b' = b \/ exists n, subject ℓ = Some n /\ OpenMove (foreign_to γ n) k (bst b) (bst b')).
  Proof.
    intros I H Hb Hs; pose proof (ii_wf _ _ _ _ I) as W.
    destruct (key_step K_eq_dec Σ prog γ γ' ℓ k W (ii_decl _ _ _ _ I) H)
      as [E|(n & f & Hn & Hl & _ & M)].
    { exists b; rewrite E; auto. }
    assert (Es : subject ℓ = Some n) by (destruct Hl as [-> | ->]; reflexivity).
    assert (Hno : n <> owner b) by congruence.
    (* the subject does not provide k: its provider is another fiber *)
    assert (Hk : kmem K_eq_dec k (provs Σ (prog (fcomp f))) = false).
    { destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo & Hfo & _ & Hko & _).
      destruct (kmem K_eq_dec k (provs Σ (prog (fcomp f)))) eqn:E; [exfalso | reflexivity].
      pose proof (wf_disjoint K_eq_dec Σ prog γ W n (owner b) f fo Hno Hn Hfo) as Dj.
      unfold kmem, keqb in E, Hko; apply existsb_exists in E as (k1 & I1 & E1).
      apply existsb_exists in Hko as (k2 & I2 & E2).
      destruct (K_eq_dec k k1) as [<-|]; [|discriminate]; destruct (K_eq_dec k k2) as [<-|]; [|discriminate].
      exact (disjoint_overlaps K_eq_dec _ _ Dj k I1 I2). }
    rewrite Hb in M; inversion M as [b0 a κ acc w s' g o Hlf Hr E1 E2
                                    |b0 t g acc w z Hlf E1 E2
                                    | |b0 acc w z Hlf Ho _ E1 E2]; subst b0.
    - eexists; split; [reflexivity|]; cbn; split; [reflexivity|]; split; [reflexivity|]; right.
      exists n; split; [exact Es|].
      apply (om_op _ _ _ a (next γ) s' g o); [intros L; lia | | exact Hr].
      apply (HA (fcomp f) k a); [|exact Hk].
      refine (Sub_OpAt Σ k a _ _ (proj1 (pv_fib Σ prog γ (ii_prov _ _ _ _ I) n f Hn) _ _ _ Hlf) _).
      apply at_here.
    - eexists; split; [reflexivity|]; cbn; split; [reflexivity|]; split; [reflexivity|]; right.
      exists n; split; [exact Es|].
      assert (Hin : In (UOp Σ k (pid b) t g) (acc_of (life f))) by (rewrite Hlf; left; reflexivity).
      destruct (proj2 (pv_fib Σ prog γ (ii_prov _ _ _ _ I) n f Hn) k (pid b) t g Hin)
        as (_ & _ & a & s & s' & o & Ha & Hr).
      apply (om_undo _ _ _ a t g); [intros _; exists f, k, (pid b), g; auto | exact (HA _ k a Ha Hk) |].
      exists s, s', o; exact Hr.
    - congruence.
  Qed.

  Notation any := (fun _ : nat => True).

  Lemma openmove_mono (T T' : nat -> Prop) k s s' :
    (forall t, T t -> T' t) -> OpenMove T k s s' -> OpenMove T' k s s'.
  Proof. intros HT [a t s1 g o Ht|a t g Ht]; [eapply om_op | eapply om_undo]; eauto. Qed.

  (** A step not taken at the provider leaves its key bound, under the
      same pid and owner, and moves the state along an open move at most. *)
  Theorem outsider_step γ γ' ℓ k b :
    IInv γ -> step γ ℓ = Some γ' -> binds γ k = Some b -> subject ℓ <> Some (owner b) ->
    exists b', binds γ' k = Some b' /\ pid b' = pid b /\ owner b' = owner b /\
      (bst b' = bst b \/ OpenMove any k (bst b) (bst b')).
  Proof.
    intros I H Hb Hs.
    destruct (outsider_step_tok γ γ' ℓ k b I H Hb Hs) as (b' & Hb' & Hp & Ho & HM).
    exists b'; split; [exact Hb'|]; split; [exact Hp|]; split; [exact Ho|].
    destruct HM as [-> |(n & _ & M)]; [left; reflexivity | right].
    exact (openmove_mono _ _ k _ _ (fun _ _ => Logic.I) M).
  Qed.

  Local Notation run_labels := (run_labels K_eq_dec Σ prog).

  (** No step of the run is taken at fiber [n]. *)
  Definition Idle (n : nat) (ls : list (@Label C)) : Prop :=
    Forall (fun ℓ => subject ℓ <> Some n) ls.

  Theorem outsider_run γ γ' ls k b :
    IInv γ -> run_labels γ ls = Some γ' -> binds γ k = Some b -> Idle (owner b) ls ->
    exists b', binds γ' k = Some b' /\ pid b' = pid b /\ owner b' = owner b /\
      clos_refl_trans _ (OpenMove any k) (bst b) (bst b').
  Proof.
    revert γ b; induction ls as [|ℓ ls IH]; cbn [Calculus.run_labels]; intros γ b I H Hb HN.
    - injection H as <-; exists b; repeat split; auto; apply rt_refl.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      inversion HN as [|? ? N1 N2]; subst.
      destruct (outsider_step γ γ1 ℓ k b I Hs Hb N1) as (b1 & Hb1 & Hp1 & Ho1 & HM).
      rewrite <- Ho1 in N2.
      destruct (IH γ1 b1 (iinv_step K_eq_dec Σ prog γ γ1 ℓ I Hs) H Hb1 N2) as (b' & Hb' & Hp & Ho & R).
      exists b'; split; [exact Hb'|]; split; [congruence|]; split; [congruence|].
      destruct HM as [E|M]; [rewrite <- E; exact R | exact (rt_trans _ _ _ _ _ (rt_step _ _ _ _ M) R)].
  Qed.

  (** What every open operation and every undo of one keeps, outsiders
      keep. *)
  Corollary outsiders_keep (J : St Σ -> Prop) γ γ' ls k b :
    (forall a t s s' g o, A k a -> run a t s = Some (s', g, o) -> J s -> J s') ->
    (forall a t g s, A k a -> yields a t g -> J s -> J (g s)) ->
    IInv γ -> run_labels γ ls = Some γ' -> binds γ k = Some b -> Idle (owner b) ls ->
    J (bst b) -> exists b', binds γ' k = Some b' /\ pid b' = pid b /\ J (bst b').
  Proof.
    intros J1 J2 I H Hb HN HJ.
    destruct (outsider_run γ γ' ls k b I H Hb HN) as (b' & Hb' & Hp & _ & R).
    exists b'; split; [exact Hb'|]; split; [exact Hp|].
    clear - J1 J2 R HJ; induction R as [s s' [a t s1 g o _ Ha Hr|a t g _ Ha Hy]| |]; eauto.
  Qed.

  (** An undo item of a fiber that takes no step stays where it is, and
      its token is no other fiber's. So a fact about the state that every
      open move under another token keeps is kept: an outsider never
      removes what somebody else put there. The holder [m] of the item may
      be the provider or another dependent. *)
  Theorem outsiders_keep_item (J : St Σ -> Prop) γ γ' ls k b m fm k0 p0 t0 g0 :
    (forall a t s s' g o, t <> t0 -> A k a -> run a t s = Some (s', g, o) -> J s -> J s') ->
    (forall a t g s, t <> t0 -> A k a -> yields a t g -> J s -> J (g s)) ->
    IInv γ -> run_labels γ ls = Some γ' -> binds γ k = Some b ->
    fibers γ m = Some fm -> In (UOp Σ k0 p0 t0 g0) (acc_of (life fm)) ->
    Idle (owner b) ls -> Idle m ls ->
    J (bst b) -> exists b', binds γ' k = Some b' /\ pid b' = pid b /\ J (bst b').
  Proof.
    intros J1 J2; revert γ b fm; induction ls as [|ℓ ls IH]; cbn [Calculus.run_labels];
      intros γ b fm I H Hb Hm Hin No Nm HJ.
    - injection H as <-; exists b; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      inversion No as [|? ? No1 No2]; inversion Nm as [|? ? Nm1 Nm2]; subst.
      pose proof (ii_wf _ _ _ _ I) as W; pose proof (ii_prov _ _ _ _ I) as PV.
      destruct (outsider_step_tok γ γ1 ℓ k b I Hs Hb No1) as (b1 & Hb1 & Hp1 & Ho1 & HM).
      assert (HJ1 : J (bst b1)).
      { destruct HM as [-> |(n & Hn & M)]; [exact HJ|].
        assert (Ht : forall t, foreign_to γ n t -> t <> t0).
        { intros t HF ->.
          destruct (proj2 (pv_fib Σ prog γ PV m fm Hm) _ _ _ _ Hin) as (_ & L & _).
          destruct (HF L) as (f & k1 & p1 & g1 & Hf & Hin1).
          assert (Nn : n <> m) by congruence.
          exact (pv_tok Σ prog γ PV n m f fm k1 p1 g1 k0 p0 g0 t0 Nn Hf Hm Hin1 Hin). }
        destruct M as [a t s1 g o T Ha Hr|a t g T Ha Hy]; eauto. }
      assert (Hm1 : exists fm1, fibers γ1 m = Some fm1 /\ In (UOp Σ k0 p0 t0 g0) (acc_of (life fm1))).
      { destruct (fiber_frame K_eq_dec Σ prog γ γ1 ℓ m Hs (wf_names _ _ _ _ W m fm Hm))
          as [E|[E|(n & f & g & acc & w & z & _ & _ & _ & Hg & E)]].
        - exists fm; rewrite E; auto.
        - contradiction.
        - rewrite Hm in Hg; injection Hg as <-; eexists; split; [exact E | exact Hin]. }
      destruct Hm1 as (fm1 & Hm1 & Hin1); rewrite <- Ho1 in No2.
      destruct (IH γ1 b1 fm1 (iinv_step K_eq_dec Σ prog γ γ1 ℓ I Hs) H Hb1 Hm1 Hin1 No2 Nm2 HJ1)
        as (b' & Hb' & Hp & HJ').
      exists b'; split; [exact Hb'|]; split; [congruence | exact HJ'].
  Qed.
End KeyPolicy.
