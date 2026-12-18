(** * No state to migrate (research/components-dsu.md C2, step 1)

    DSU migrates state from an old version to a new one. In the core
    calculus there is nothing to migrate: when an Unloading provider
    withdraws a provision ([L-Undo] on its [UProv]), the binding's state is,
    up to ≃, the initial state the provision was created with
    ([withdraw_initial]; on reachable states [withdraw_initial_reachable]).
    This needs, of the section's hypotheses, [Bounded] bodies ([HK]),
    complete provision ([Total]), well-behaved operations ([Hwb]),
    inverses that do not depend on the state ([HUI], i.e. [UniformInv])
    and the confluence tier's [RevAfter] ([HRI]); the theorem itself asks
    [SInv] and [OpSrc] of the state. Without them it fails: the variable
    store is not [UniformInv], and a provider of x = 0 with two dependents
    setting x := 1 and x := 2, unloaded in insertion order, withdraws the
    provision holding x = 1 (docs/review/REVIEW.md, M1).
    Under them, every operation on the provision has been undone by then:
    the dependents', because the guard [held] waited for them to unload;
    the provider's own, because they sit above the [UProv] in its
    accumulator, which is popped last in, first out.

    The one new invariant is [OpSrc]: an operation item of a fiber names
    either the provision its view resolved for that key (a declared key) or
    a provision whose [UProv] lies below it in the same accumulator (an own
    key). [acc_step] says how one step can change a fiber's accumulator, and
    [opsrc_step] that the invariant holds along every execution. The rest is
    [StateInv.INV]: a binding's state is its initial state followed by the
    operations still pending on it.

    A migration extension (a persistent part of the state that unloading
    keeps, and [O-Upgrade] carrying it to the new version through τ) would
    start from this lemma: whatever survives an unload must live outside
    the effect state the calculus tracks. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv ProvCheck.
Import ListNotations.

Section NoMigration.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation cdeps c := (deps Σ (prog c)).

  (** What an operation item may name. *)
  Definition OpOK (f : Fiber) (k : K) (p : nat) (below : list Undo) : Prop :=
    if kmem K_eq_dec k (cdeps (fcomp f)) then In (k, p) (view_of (life f))
    else In (UProv Σ k p) below.

  Definition OpSrc (γ : State) : Prop :=
    forall m f l1 k p t g l2, fibers γ m = Some f ->
      acc_of (life f) = l1 ++ UOp Σ k p t g :: l2 -> OpOK f k p l2.

  Lemma opsrc_init : OpSrc (@init K Σ C).
  Proof. intros m f l1 k p t g l2 H; discriminate. Qed.

  (** How a step changes a fiber's accumulator. *)
  Definition Pushed (γ : State) (m : nat) (f : Fiber) (u : Undo) : Prop :=
    (forall k p t g, u = UOp Σ k p t g ->
       if kmem K_eq_dec k (cdeps (fcomp f)) then In (k, p) (view_of (life f))
       else exists b, binds γ k = Some b /\ pid b = p /\ owner b = m).

  Lemma acc_step (γ γ' : State) ℓ m fm' :
    WF γ -> step γ ℓ = Some γ' -> fibers γ' m = Some fm' -> acc_of (life fm') <> [] ->
    exists fm, fibers γ m = Some fm /\ fcomp fm' = fcomp fm /\
      (is_installed (life fm) = true -> view_of (life fm') = view_of (life fm)) /\
      is_installed (life fm') = true /\
      (acc_of (life fm') = acc_of (life fm) \/
       (exists u, acc_of (life fm) = u :: acc_of (life fm')) \/
       (exists u, acc_of (life fm') = u :: acc_of (life fm) /\ is_installed (life fm) = true /\
                  Pushed γ m fm u)).
  Proof.
    intros W H Hm' Hne.
    assert (Hi' : is_installed (life fm') = true) by (destruct (life fm'); cbn in *; congruence).
    destruct (fibers γ m) as [fm|] eqn:Hm.
    2: { destruct (new_fiber K_eq_dec Σ prog γ γ' ℓ m fm' W H Hm Hm') as [_ E].
         rewrite E in Hne; contradiction. }
    exists fm; split; [reflexivity|].
    destruct (fiber_step K_eq_dec Σ prog γ γ' ℓ m fm fm' W H Hm Hm') as (Hc & _ & _ & Hv).
    split; [exact Hc|]; split; [intros Hi; exact (Hv Hi Hi')|]; split; [exact Hi'|].
    (* A fiber other than the subject keeps its life. *)
    assert (Keep : forall γ1 n f l, fibers γ1 m = fibers γ m -> m <> n ->
              fibers (set_life Σ γ1 n f l) m = Some fm' -> life fm' = life fm).
    { intros γ1 n f l E Hne' H1; rewrite fibers_set_life in H1.
      destruct (Nat.eqb_spec m n); [contradiction|]; rewrite E, Hm in H1; congruence. }
    assert (Same : life fm' = life fm -> acc_of (life fm') = acc_of (life fm)) by (intros ->; reflexivity).
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [step] in H.
    - destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      cbn in Hm'; unfold fupd in Hm'.
      destruct (Nat.eqb_spec m (next γ)) as [Em|_].
      + subst m; pose proof (wf_names K_eq_dec Σ prog γ W _ _ Hm); lia.
      + left; apply Same; congruence.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; injection H as <-.
      apply fibers_set_fiber_inv in Hm' as [[-> ->]|[_ H1]]; left; [rewrite Hn in Hm; injection Hm as <-; reflexivity | congruence].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne'].
      + apply (fibers_at Σ) in Hm'; subst fm'; cbn in Hne; contradiction.
      + left; apply Same; exact (Keep γ n f _ eq_refl Hne' Hm').
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate.
      destruct (target Σ prog γ n); [|discriminate]; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne'].
      + apply (fibers_at Σ) in Hm'; subst fm'; cbn in Hne; contradiction.
      + left; apply Same; exact (Keep γ n f _ eq_refl Hne' Hm').
    - (* LStep *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ n P w); [|discriminate]; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne'].
      + rewrite Hn in Hm; injection Hm as <-.
        rewrite Hl.
        destruct P as [| |k a κ|k s P0|c P0]; cbn [load_step] in Hm'.
        * apply (fibers_at Σ) in Hm'; subst fm'; left; reflexivity.
        * apply (fibers_at Σ) in Hm'; subst fm'; left; reflexivity.
        * destruct (kmem K_eq_dec k (deps Σ (prog (fcomp f)))) eqn:Hd.
          -- destruct (lookup_view K_eq_dec k w) as [p|] eqn:Ev; [destruct (binds γ k) as [b|]; [destruct (Nat.eqb_spec (pid b) p)|]|];
               try (apply (fibers_at Σ) in Hm'; subst fm'; left; reflexivity).
             destruct (run a (next γ) (bst Σ b)) as [[[s' g] o]|];
               apply (fibers_at Σ) in Hm'; subst fm'; [|left; reflexivity].
             right; right; exists (UOp Σ k p (next γ) g); split; [reflexivity|]; split; [reflexivity|].
             intros k' p' t' g' E; injection E as E1 E2 E3 E4; subst k' p' t' g'; rewrite Hd, Hl; cbn.
             exact (ProvCheck.lookup_view_In K_eq_dec k w p Ev).
          -- destruct (binds γ k) as [b|] eqn:Hb.
             2: { apply (fibers_at Σ) in Hm'; subst fm'; left; reflexivity. }
             destruct (Nat.eqb_spec (owner b) n) as [Ho|Ho].
             2: { apply (fibers_at Σ) in Hm'; subst fm'; left; reflexivity. }
             rewrite Nat.eqb_refl in Hm'.
             destruct (run a (next γ) (bst Σ b)) as [[[s' g] o]|];
               apply (fibers_at Σ) in Hm'; subst fm'; [|left; reflexivity].
             right; right; exists (UOp Σ k (pid b) (next γ) g); split; [reflexivity|]; split; [reflexivity|].
             intros k' p' t' g' E; injection E as E1 E2 E3 E4; subst k' p' t' g'; rewrite Hd; eauto.
        * destruct (kmem K_eq_dec k (provs Σ (prog (fcomp f)))); [destruct (binds γ k)|];
            apply (fibers_at Σ) in Hm'; subst fm'; try (left; reflexivity).
          right; right; eexists; split; [reflexivity|]; split; [reflexivity|]; intros k' p' t' g' E; discriminate.
        * destruct (conflict K_eq_dec Σ prog γ c);
            apply (fibers_at Σ) in Hm'; subst fm'; [left; reflexivity|].
          right; right; eexists; split; [reflexivity|]; split; [reflexivity|]; intros k' p' t' g' E; discriminate.
      + destruct (load_step_shape K_eq_dec Σ prog γ n f P acc w W Hn Hl) as (γ1 & l & E & [Hk _] & _).
        rewrite E, fibers_set_life in Hm'; destruct (Nat.eqb_spec m n); [contradiction|].
        rewrite (Hk m fm Hm) in Hm'; left; apply Same; congruence.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ n w); [discriminate|]; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne'].
      + apply (fibers_at Σ) in Hm'; subst fm'; rewrite Hn in Hm; injection Hm as <-; rewrite Hl; left; reflexivity.
      + left; apply Same; exact (Keep γ n f _ eq_refl Hne' Hm').
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ n w); [discriminate|]; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne'].
      + apply (fibers_at Σ) in Hm'; subst fm'; rewrite Hn in Hm; injection Hm as <-; rewrite Hl; left; reflexivity.
      + left; apply Same; exact (Keep γ n f _ eq_refl Hne' Hm').
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      destruct (undo_step_shape K_eq_dec Σ γ γ' n f u acc w z H) as (γ1 & -> & E).
      destruct (Nat.eqb_spec m n) as [->|Hne'].
      + apply (fibers_at Σ) in Hm'; subst fm'; rewrite Hn in Hm; injection Hm as <-; rewrite Hl.
        right; left; exists u; reflexivity.
      + left; apply Same; exact (Keep γ1 n f _ (f_equal (fun F => F m) E) Hne' Hm').
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|[k p t g|k p|m0] acc] w z]; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      unheld H; destruct (Calculus.disposed Σ g); [discriminate|]; injection H as <-.
      apply fibers_set_fiber_inv in Hm' as [[-> ->]|[_ H1]]; left; [rewrite Hg in Hm; injection Hm as <-; reflexivity | congruence].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z]; try discriminate; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne'].
      + apply (fibers_at Σ) in Hm'; subst fm'; cbn in Hne; contradiction.
      + left; apply Same; exact (Keep γ n f _ eq_refl Hne' Hm').
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [z| | |]; try discriminate.
      destruct (Calculus.disposed Σ f && negb (has_child Σ γ n)); [|discriminate]; injection H as <-.
      cbn in Hm'; unfold fupd in Hm'.
      destruct (Nat.eqb_spec m n); [discriminate | left; apply Same; congruence].
    - (* OReact *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|]; [|discriminate].
      destruct (Calculus.disposed Σ f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne'].
      + apply (fibers_at Σ) in Hm'; subst fm'; rewrite Hn in Hm; injection Hm as <-; rewrite Hl.
        right; right; eexists; split; [reflexivity|]; split; [reflexivity|]; intros k' p' t' g' E; discriminate.
      + rewrite fibers_set_life in Hm'; destruct (Nat.eqb_spec m n); [contradiction|].
        cbn in Hm'; unfold fupd in Hm'.
        destruct (Nat.eqb_spec m (next γ)) as [Em|_].
        * subst m; pose proof (wf_names K_eq_dec Σ prog γ W _ _ Hm); lia.
        * left; apply Same; congruence.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (Calculus.disposed Σ f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|] eqn:Hl; try discriminate; injection H as <-;
        (destruct (Nat.eqb_spec m n) as [->|Hne'];
         [apply (fibers_at Σ) in Hm'; subst fm'; rewrite Hn in Hm; injection Hm as <-; rewrite Hl; left; reflexivity
         | left; apply Same; exact (Keep γ n f _ eq_refl Hne' Hm')]).
  Qed.

  Theorem opsrc_step (γ γ' : State) ℓ : WF γ -> OpSrc γ -> step γ ℓ = Some γ' -> OpSrc γ'.
  Proof.
    intros W OS H m fm' l1 k p t g l2 Hm' Ha.
    assert (Hne : acc_of (life fm') <> []) by (rewrite Ha; destruct l1; discriminate).
    destruct (acc_step γ γ' ℓ m fm' W H Hm' Hne) as (fm & Hm & Hc & Hv & Hi' & [Eq|[(u & Ep)|(u & Ep & Hi & Pu)]]);
      unfold OpOK; rewrite Hc.
    - assert (Hi : is_installed (life fm) = true)
        by (destruct (life fm); cbn in Eq |- *; auto; rewrite Ha in Eq; destruct l1; discriminate).
      rewrite (Hv Hi); rewrite Eq in Ha.
      exact (OS m fm l1 k p t g l2 Hm Ha).
    - assert (Hi : is_installed (life fm) = true) by (destruct (life fm); cbn in Ep |- *; auto; discriminate).
      rewrite (Hv Hi); rewrite Ha in Ep.
      exact (OS m fm (u :: l1) k p t g l2 Hm Ep).
    - rewrite (Hv Hi).
      rewrite Ep in Ha; destruct l1 as [|u' l1]; cbn in Ha; injection Ha as Eu Ha.
      + subst u; rewrite <- Ha.
        pose proof (Pu k p t g eq_refl) as P.
        destruct (kmem K_eq_dec k (cdeps (fcomp fm))); [exact P|].
        destruct P as (b & Hb & Hp & Ho).
        destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo & Hfo & _ & _ & Hu).
        rewrite Ho, Hm in Hfo; injection Hfo as <-; rewrite Hp in Hu; exact Hu.
      + exact (OS m fm l1 k p t g l2 Hm Ha).
  Qed.

  Theorem opsrc_reachable ls (γ : State) :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> OpSrc γ.
  Proof.
    assert (G : forall γ0, WF γ0 -> OpSrc γ0 -> run_labels K_eq_dec Σ prog γ0 ls = Some γ -> OpSrc γ).
    { induction ls as [|ℓ ls IH]; intros γ0 W OS H; cbn in H; [injection H as <-; exact OS|].
      destruct (step γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
      exact (IH γ1 (preservation K_eq_dec Σ prog γ0 γ1 ℓ W Hs) (opsrc_step γ0 γ1 ℓ W OS Hs) H). }
    exact (G _ (wf_init K_eq_dec Σ prog) opsrc_init).
  Qed.

  (** ** Nothing is pending on a provision being withdrawn *)
  Theorem withdraw_no_items (γ : State) n f k p acc w z :
    WF γ -> OpSrc γ -> fibers γ n = Some f -> life f = Unloading Σ (UProv Σ k p :: acc) w z ->
    held Σ γ n (UProv Σ k p :: acc) = false ->
    forall m fm t g, fibers γ m = Some fm -> ~ In (UOp Σ k p t g) (acc_of (life fm)).
  Proof.
    intros W OS Hn Hl Hh m fm t g Hm Hin.
    apply in_split in Hin as (l1 & l2 & Ha).
    pose proof (OS m fm l1 k p t g l2 Hm Ha) as Ok; unfold OpOK in Ok.
    destruct (wf_uprov K_eq_dec Σ prog γ W n f k p Hn ltac:(rewrite Hl; left; reflexivity))
      as (b & Hb & Hp & Ho).
    destruct (kmem K_eq_dec k (cdeps (fcomp fm))) eqn:Hd.
    - (* a dependent still resolves p: then it relies on n, or it is n itself *)
      destruct (wf_view K_eq_dec Σ prog γ W m fm k p Hm Ok) as (b' & Hb' & Hp' & Ho').
      rewrite Hb in Hb'; injection Hb' as <-.
      destruct (Nat.eq_dec m n) as [->|Hmn]; [exact (Ho' Ho)|].
      assert (Hr : relied Σ γ n p = true).
      { unfold relied; apply existsb_exists; exists m; split; [exact (in_names K_eq_dec Σ prog γ m fm W Hm)|].
        apply andb_true_iff; split; [apply negb_true_iff, Nat.eqb_neq; exact Hmn|].
        unfold resolves; rewrite Hm, (view_installed Σ _ k p Ok); cbn.
        apply existsb_exists; exists (k, p); split; [exact Ok | apply Nat.eqb_refl]. }
      assert (Hh' : held Σ γ n (UProv Σ k p :: acc) = true)
        by (unfold held; cbn; rewrite Hr; reflexivity).
      congruence.
    - (* an own key: its UProv is below the item, so m owns p; m is n, and n's
         accumulator holds two UProv items for k *)
      destruct (wf_uprov K_eq_dec Σ prog γ W m fm k p Hm ltac:(rewrite Ha; apply in_or_app; right; right; exact Ok))
        as (b' & Hb' & _ & Ho').
      rewrite Hb in Hb'; injection Hb' as <-.
      rewrite Ho in Ho'; subst m.
      rewrite Hn in Hm; injection Hm as <-; rewrite Hl in Ha.
      destruct l1 as [|u l1]; cbn in Ha; injection Ha as E Ha; [discriminate|]; subst u.
      pose proof (wf_uprov_unique K_eq_dec Σ prog γ W n f Hn) as U; rewrite Hl in U.
      apply (U k p [] acc eq_refl p); cbn; rewrite Ha.
      apply in_or_app; right; right; exact Ok.
  Qed.
End NoMigration.

(** ** The binding is back at its initial state *)
Section Initial.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Local Notation S := (St Σ).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Hypothesis Total : forall c k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).
  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPair Σ prog k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (CoPair Σ prog k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPair Σ prog k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  Local Notation SInv := (SInv K_eq_dec Σ prog Kb).

  (** At the step that withdraws a provision, its state is ≃ the state it
      was created with: unloading leaves nothing behind to migrate. *)
  Theorem withdraw_initial (γ : @State K Σ C) n f k p acc w z b :
    SInv γ -> OpSrc K_eq_dec Σ prog γ ->
    fibers Σ γ n = Some f -> life Σ f = Unloading Σ (UProv Σ k p :: acc) w z ->
    held Σ γ n (UProv Σ k p :: acc) = false ->
    binds Σ γ k = Some b -> pid Σ b = p ->
    exists s0, inilog Σ γ p = Some s0 /\ bst Σ b ≃ s0.
  Proof.
    intros SI OS Hn Hl Hh Hb Hp.
    pose proof (sinv_wf K_eq_dec Σ prog Kb γ SI) as W.
    destruct (s_inv K_eq_dec Σ prog Kb γ SI k b Hb)
      as (s0 & L & s & Hi & [_ HL] & Hr & Hs).
    rewrite Hp in Hi, HL.
    assert (L0 : L = []).
    { destruct L as [|[a t] L]; [reflexivity|exfalso].
      destruct (proj1 (HL a t) (or_introl eq_refl)) as [(m & fm & g & Hm & Hin) _].
      apply (in_uops Σ) in Hin.
      exact (withdraw_no_items K_eq_dec Σ prog γ n f k p acc w z W OS Hn Hl Hh m fm t g Hm Hin). }
    subst L; inversion Hr; subst; eauto.
  Qed.

  (** Along every execution from the initial state. *)
  Corollary withdraw_initial_reachable ls (γ : @State K Σ C) n f k p acc w z b :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ ->
    fibers Σ γ n = Some f -> life Σ f = Unloading Σ (UProv Σ k p :: acc) w z ->
    held Σ γ n (UProv Σ k p :: acc) = false ->
    binds Σ γ k = Some b -> pid Σ b = p ->
    exists s0, inilog Σ γ p = Some s0 /\ bst Σ b ≃ s0.
  Proof.
    intros R; apply withdraw_initial; [|exact (opsrc_reachable K_eq_dec Σ prog ls γ R)].
    assert (G : forall γ0, SInv γ0 -> run_labels K_eq_dec Σ prog γ0 ls = Some γ -> SInv γ).
    { clear R; induction ls as [|ℓ ls IH]; intros γ0 SI H; cbn in H; [injection H as <-; exact SI|].
      destruct (step K_eq_dec Σ prog γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
      exact (IH γ1 (sinv_step K_eq_dec Σ prog Kb HK Total (wb_all _ Hwb) (ui_all _ HUI) HRI γ0 γ1 ℓ SI Hs) H). }
    exact (G _ (sinv_init K_eq_dec Σ prog Kb) R).
  Qed.
End Initial.
