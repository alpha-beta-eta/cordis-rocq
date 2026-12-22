(** * The root ledger, for extensions that re-choose root components

    [Dynamic.v] matches the roots of two executions by insertion index;
    its ledger records that the [i]-th inserted root has the [i]-th
    inserted component. Once an extension re-chooses a root's component
    at its begin (its presence set, [Ext/OptDynamic.v]; its selection,
    keys' [ScopedDynamic.v]), the root's component is only related to the
    input that inserted it. [Ledger Rec] records the relation [Rec]
    instead: what the extension keeps of an input in the root it inserts.

    The input type [I] need not be the component type [C]: an extension
    may insert by base component and build the root's component itself.

    - Its preservation under a lifecycle step is proved once from facts
      about the step ([Frame]): the counter does not go down, new fibers
      take fresh names, parents stay, and roots stay with [Rec] kept
      ([ledger_frame]).
    - An insertion ([ledger_insert]) and the other orchestration steps
      ([ledger_noins]) keep it.
    - At a settled state with no failed fiber, each root's label picks out
      a surviving input related to it ([final_slab]), each surviving input
      is some root's ([root_at]), and labels are injective
      ([ledger_rootinj]). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateConf SpawnConf Dynamic.
Import ListNotations.

Section RootLedger.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Context {I : Type} (Rec : I -> C -> Prop).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Input := (@Input I).
  Local Notation fibers := (fibers Σ).
  Local Notation next := (Calculus.next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation step := (Calculus.step K_eq_dec Σ prog).

  Record Ledger (γ : State) (rs : list nat) (done : list Input) : Prop := {
    lg_len : length rs = length (icomps done);
    lg_nodup : NoDup rs;
    lg_lt : forall n, In n rs -> n < next γ;
    lg_dis : forall i, In (IDis i) done -> i < length rs;
    lg_at : forall i n, nth_error rs i = Some n ->
      (fibers γ n = None /\ In (IDis i) done) \/
      (exists f, fibers γ n = Some f /\ fparent f = None /\
         (exists x, nth_error (icomps done) i = Some x /\ Rec x (fcomp f)) /\
         (disposed f = true <-> In (IDis i) done));
    lg_root : forall n f, fibers γ n = Some f -> fparent f = None -> In n rs
  }.

  Lemma ledger_init : Ledger (@init K Σ C) [] [].
  Proof.
    split; cbn; try (intros; contradiction); try reflexivity; [constructor | | ].
    - intros [|i] n E; discriminate.
    - intros n f E; discriminate.
  Qed.

  (** What a lifecycle step may do to fibers. *)
  Definition Frame (γ γ' : State) : Prop :=
    next γ <= next γ' /\
    (forall n f', fibers γ n = None -> fibers γ' n = Some f' -> next γ <= n) /\
    (forall n f f', fibers γ n = Some f -> fibers γ' n = Some f' -> fparent f' = fparent f) /\
    (forall m f', fibers γ' m = Some f' -> fparent f' = None ->
       exists f, fibers γ m = Some f /\ fparent f = None /\
                 (forall x, Rec x (fcomp f) -> Rec x (fcomp f')) /\ disposed f = disposed f') /\
    (forall m f, fibers γ m = Some f -> fparent f = None -> disposed f = false ->
       exists f', fibers γ' m = Some f').

  Lemma ledger_frame (γ γ' : State) rs done :
    Ledger γ rs done -> Frame γ γ' -> Ledger γ' rs done.
  Proof.
    intros L (Hnx & Hnew & Hpar & RK1 & RK2).
    split; [exact (lg_len _ _ _ L) | exact (lg_nodup _ _ _ L) | | exact (lg_dis _ _ _ L) | |].
    - intros n Hn; pose proof (lg_lt _ _ _ L n Hn); lia.
    - intros i n Hn.
      pose proof (lg_lt _ _ _ L n (nth_error_In _ _ Hn)) as Hlt.
      destruct (lg_at _ _ _ L i n Hn) as [[Nn D]|(f & Hf & Pf & (x & Cx & Rx) & Df)].
      + left; split; [|exact D].
        destruct (fibers γ' n) as [f'|] eqn:E; [|reflexivity].
        pose proof (Hnew n f' Nn E); lia.
      + destruct (fibers γ' n) as [f'|] eqn:E.
        * right; exists f'.
          assert (Pf' : fparent f' = None) by (rewrite (Hpar n f f' Hf E); exact Pf).
          destruct (RK1 n f' E Pf') as (f0 & H0 & _ & R0 & D0).
          rewrite Hf in H0; injection H0 as <-.
          split; [reflexivity|]; split; [exact Pf'|]; split; [exists x; split; [exact Cx | exact (R0 x Rx)]|].
          rewrite <- D0; exact Df.
        * left; split; [reflexivity|]; apply Df.
          destruct (disposed f) eqn:Hd; [reflexivity|].
          destruct (RK2 n f Hf Pf Hd) as (f' & Hf'); congruence.
    - intros n f' Hn Hp; destruct (RK1 n f' Hn Hp) as (f & Hf & Pf & _); exact (lg_root _ _ _ L n f Hf Pf).
  Qed.

  (** The first three facts, for a core step. *)
  Lemma core_frame (γ γ' : State) ℓ :
    Preservation.WF K_eq_dec Σ prog γ -> step γ ℓ = Some γ' ->
    next γ <= next γ' /\
    (forall n f', fibers γ n = None -> fibers γ' n = Some f' -> next γ <= n) /\
    (forall n f f', fibers γ n = Some f -> fibers γ' n = Some f' -> fparent f' = fparent f).
  Proof.
    intros W H; split; [exact (step_next K_eq_dec Σ prog γ γ' ℓ H)|]; split.
    - intros n f' Nn E; destruct (new_fiber K_eq_dec Σ prog γ γ' ℓ n f' W H Nn E) as [-> _]; lia.
    - intros n f f' Hf Hf'; exact (proj1 (proj2 (fiber_step K_eq_dec Σ prog γ γ' ℓ n f f' W H Hf Hf'))).
  Qed.

  (** ** Orchestration steps keep the ledger *)
  Lemma ledger_setf (γ : State) rs done x i n f f' :
    Ledger γ rs done -> nth_error rs i = Some n -> fibers γ n = Some f ->
    fcomp f' = fcomp f -> fparent f' = fparent f ->
    icomps [x] = [] -> (forall j, In (IDis j) [x] -> j = i) ->
    (disposed f' = true <-> disposed f = true \/ In (IDis i) [x]) ->
    Ledger (set_fiber Σ γ n f') rs (done ++ [x]).
  Proof.
    intros L Hn Hf Ec Ep Ex Hx Hd.
    assert (F : forall m, fibers (set_fiber Σ γ n f') m = if Nat.eqb m n then Some f' else fibers γ m)
      by (intros; reflexivity).
    assert (Di : forall j, In (IDis j) (done ++ [x]) <-> In (IDis j) done \/ (j = i /\ In (IDis j) [x])).
    { intros j; rewrite in_app_iff; split; [intros [A|A]; [left; exact A | right; split; [exact (Hx j A) | exact A]]|].
      intros [A|[_ A]]; [left | right]; exact A. }
    assert (Ic : icomps (done ++ [x]) = icomps done) by (rewrite icomps_app, Ex, app_nil_r; reflexivity).
    split; [rewrite Ic; exact (lg_len _ _ _ L) | exact (lg_nodup _ _ _ L) | exact (lg_lt _ _ _ L) | | |].
    - intros j Hj; apply Di in Hj as [Hj|[-> _]]; [exact (lg_dis _ _ _ L j Hj)|].
      apply nth_error_Some; congruence.
    - intros j m Hm; rewrite F, Ic.
      destruct (Nat.eqb_spec m n) as [->|Hne].
      + assert (j = i) as ->.
        { apply (proj1 (NoDup_nth_error rs) (lg_nodup _ _ _ L) j i); [apply nth_error_Some | ]; congruence. }
        destruct (lg_at _ _ _ L i n Hn) as [[Nn _]|(f0 & Hf0 & Pf0 & Cf0 & Df0)]; [congruence|].
        rewrite Hf in Hf0; injection Hf0 as <-.
        right; exists f'; split; [reflexivity|]; split; [congruence|]; split; [rewrite Ec; exact Cf0|].
        rewrite Hd, Df0, Di; split; [intros [A|A]; [left; exact A | right; split; [reflexivity | exact A]]|].
        intros [A|[_ A]]; [left | right]; exact A.
      + assert (Hji : j <> i) by (intros ->; congruence).
        destruct (lg_at _ _ _ L j m Hm) as [[Nm D]|(f0 & Hf0 & Pf0 & Cf0 & Df0)].
        * left; split; [exact Nm | apply Di; left; exact D].
        * right; exists f0; split; [exact Hf0|]; split; [exact Pf0|]; split; [exact Cf0|].
          split.
          -- intros A; apply Di; left; apply Df0; exact A.
          -- intros A; apply Df0; apply Di in A as [A|[E _]]; [exact A | contradiction].
    - intros m fm Hm Hp; rewrite F in Hm.
      destruct (Nat.eqb_spec m n) as [->|]; [exact (nth_error_In _ _ Hn)|].
      exact (lg_root _ _ _ L m fm Hm Hp).
  Qed.

  (** An insertion of [c] as a fresh root of component [cf]. *)
  Lemma ledger_insert (γ : State) rs done (c : I) (cf : C) :
    Ledger γ rs done -> Rec c cf ->
    Ledger (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ)
                                        (Some (mkFiber Σ cf None false (Inactive Σ None))))))
           (rs ++ [next γ]) (done ++ [IIns c]).
  Proof.
    intros L Rc.
    assert (Ic : icomps (done ++ [IIns c]) = icomps done ++ [c]) by (rewrite icomps_app; reflexivity).
    pose proof (lg_lt _ _ _ L) as Lt.
    assert (Nin : ~ In (next γ) rs) by (intros A; pose proof (Lt _ A); lia).
    set (nf := mkFiber Σ cf None false (Inactive Σ None)).
    assert (F : forall m, fibers (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ) (Some nf)))) m =
                          if Nat.eqb m (next γ) then Some nf else fibers γ m) by (intros; reflexivity).
    assert (Di : forall j, In (IDis j) (done ++ [IIns c]) <-> In (IDis j) done).
    { intros j; rewrite in_app_iff; cbn; split; [intros [A|[A|[]]]; [exact A | discriminate] | intros A; left; exact A]. }
    assert (Lx : length (icomps done) = length rs) by (symmetry; exact (lg_len _ _ _ L)).
    split.
    - rewrite Ic, !length_app, (lg_len _ _ _ L); reflexivity.
    - apply NoDup_app; [exact (lg_nodup _ _ _ L) | constructor; [intros [] | constructor] |].
      intros a A [<-|[]]; exact (Nin A).
    - intros n Hn; cbn; apply in_app_iff in Hn as [Hn|[<-|[]]]; [pose proof (Lt n Hn); lia | lia].
    - intros j Hj; apply Di in Hj; rewrite length_app; pose proof (lg_dis _ _ _ L j Hj); cbn; lia.
    - intros j n Hn; rewrite F, Di, Ic.
      destruct (Nat.lt_ge_cases j (length rs)) as [Hj|Hj].
      + rewrite nth_error_app1 in Hn by exact Hj.
        assert (Hne : n <> next γ) by (intros ->; exact (Nin (nth_error_In _ _ Hn))).
        rewrite (proj2 (Nat.eqb_neq n (next γ)) Hne).
        destruct (lg_at _ _ _ L j n Hn) as [A|(f & Hf & Pf & (x & Cx & Rx) & Df)]; [left; exact A|].
        right; exists f; split; [exact Hf|]; split; [exact Pf|].
        split; [exists x; split; [rewrite nth_error_app1; [exact Cx|]; rewrite Lx; exact Hj | exact Rx]|].
        split; [intros A; apply Di; exact (proj1 Df A) | intros A; apply Df, Di; exact A].
      + rewrite nth_error_app2 in Hn by exact Hj.
        destruct (j - length rs) as [|q] eqn:Eq; cbn in Hn; [|destruct q; discriminate].
        injection Hn as <-; rewrite Nat.eqb_refl.
        right; exists nf; split; [reflexivity|]; split; [reflexivity|]; split.
        * exists c; split; [|exact Rc].
          rewrite nth_error_app2 by (rewrite Lx; exact Hj).
          rewrite Lx, Eq; reflexivity.
        * cbn; split; [discriminate | intros A; apply Di in A; pose proof (lg_dis _ _ _ L j A); lia].
    - intros n f Hn Hp; rewrite F in Hn; apply in_app_iff.
      destruct (Nat.eqb_spec n (next γ)) as [->|]; [right; left; reflexivity|].
      left; exact (lg_root _ _ _ L n f Hn Hp).
  Qed.

  (** A dispose, restart or reset of the [i]-th inserted root. *)
  Lemma ledger_noins (γ γ' : State) rs done x i n ℓ :
    Ledger γ rs done -> nth_error rs i = Some n ->
    (x = IDis i /\ ℓ = ODispose n) \/ (x = IRestart i /\ ℓ = ORestart n) \/ (x = IReset i /\ ℓ = OReset n) ->
    step γ ℓ = Some γ' -> Ledger γ' rs (done ++ [x]).
  Proof.
    intros L Hn [[-> ->]|[[-> ->]|[-> ->]]] St.
    - cbn [Calculus.step] in St; destruct (fibers γ n) as [f|] eqn:Hf; [|discriminate]; injection St as <-.
      apply (ledger_setf γ rs done _ i n f _ L Hn Hf); try reflexivity.
      + intros j [E|[]]; injection E as ->; reflexivity.
      + cbn; split; [intros _; right; left; reflexivity | reflexivity].
    - destruct (restart_shape K_eq_dec Σ prog γ γ' n St) as (f & acc & w & Hf & _ & _ & ->).
      apply (ledger_setf γ rs done _ i n f _ L Hn Hf); try reflexivity.
      + intros j [E|[]]; discriminate.
      + cbn; split; [intros A; left; exact A | intros [A|[E|[]]]; [exact A | discriminate]].
    - cbn [Calculus.step] in St; destruct (fibers γ n) as [f|] eqn:Hf; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate; injection St as <-.
      apply (ledger_setf γ rs done _ i n f _ L Hn Hf); try reflexivity.
      + intros j [E|[]]; discriminate.
      + cbn; split; [intros A; left; exact A | intros [A|[E|[]]]; [exact A | discriminate]].
  Qed.

  (** ** Final roots *)
  Lemma final_slab (γ : State) rs ins n f :
    Ledger γ rs ins -> settled Σ prog γ -> NoFailed Σ γ ->
    fibers γ n = Some f -> fparent f = None ->
    nth_error (sroots rs ins) (slab rs ins n) = Some n /\
    exists x, nth_error (scomps ins) (slab rs ins n) = Some x /\ Rec x (fcomp f).
  Proof.
    intros L St NF Hn Pn.
    pose proof (nth_pos rs n (lg_root _ _ _ L n f Hn Pn)) as E.
    destruct (settled_shape Σ prog γ n f St NF Hn) as [Hd _].
    destruct (lg_at _ _ _ L _ n E) as [[Nn _]|(f0 & Hf0 & _ & (x & Cx & Rx) & Df)]; [congruence|].
    rewrite Hn in Hf0; injection Hf0 as <-.
    assert (Lv : live_ix ins (pos rs n) = true) by (apply live_ix_spec; intros A; apply Df in A; congruence).
    pose proof (keepi_nth (live_ix ins) rs 0 _ n E Lv) as En.
    assert (Es : slab rs ins n = cnt (live_ix ins) 0 (pos rs n)).
    { exact (pos_nth _ _ n (keepi_nodup _ _ _ (lg_nodup _ _ _ L)) En). }
    split; [rewrite Es; exact En|]; exists x; split; [|exact Rx].
    unfold scomps; rewrite Es.
    exact (keepi_nth (live_ix ins) (icomps ins) 0 _ _ Cx Lv).
  Qed.

  Lemma ledger_rootinj (γ : State) rs ins :
    Ledger γ rs ins -> settled Σ prog γ -> NoFailed Σ γ -> RootInj Σ (slab rs ins) γ.
  Proof.
    intros L St NF n n' f f' Hn Pn Hn' Pn' E.
    destruct (final_slab γ rs ins n f L St NF Hn Pn) as (A & _).
    destruct (final_slab γ rs ins n' f' L St NF Hn' Pn') as (B & _).
    rewrite E in A; congruence.
  Qed.

  (** Every surviving input is a root's, at its label. *)
  Lemma root_at (γ : State) rs ins p x :
    Ledger γ rs ins -> nth_error (scomps ins) p = Some x ->
    exists n f, fibers γ n = Some f /\ fparent f = None /\ slab rs ins n = p /\ Rec x (fcomp f).
  Proof.
    intros L Cs; unfold scomps in Cs.
    destruct (keepi_surj _ _ _ _ _ Cs) as (i & Lv & Ci & Ei); cbn in Lv.
    assert (Hi : i < length rs).
    { rewrite (lg_len _ _ _ L); apply nth_error_Some; intros Nn; rewrite Ei in Nn; discriminate Nn. }
    destruct (nth_error rs i) as [n|] eqn:E; [|apply nth_error_None in E; lia].
    destruct (lg_at _ _ _ L i n E) as [[_ D]|(f & Hf & Pf & (x' & Cx & Rx) & _)].
    { apply live_ix_spec in Lv; contradiction. }
    exists n, f; split; [exact Hf|]; split; [exact Pf|]; split.
    - pose proof (keepi_nth (live_ix ins) rs 0 i n E Lv) as En.
      change (slab rs ins n) with (pos (keepi (live_ix ins) rs 0) n).
      rewrite (pos_nth _ _ n (keepi_nodup _ _ _ (lg_nodup _ _ _ L)) En); exact Ci.
    - rewrite Ei in Cx; injection Cx as ->; exact Rx.
  Qed.
End RootLedger.
