(** * Integrity: a plugin changes the state only through the keys it declares

    The write-side guarantee, in the shape of seL4's integrity theorem
    (Sewell et al., ITP 2011): a one-step frame relation, reflexive and
    transitive, hence a whole-run statement by induction. See
    docs/properties/INTEGRITY.md.

    - [key_step]: one step changes the binding of a key in one of four
      ways only ([KeyMove]), and only by a fiber that declares the key;
      creating and withdrawing a binding are its owner's.
    - [fiber_frame]: one step changes no fiber but the one it is taken at,
      a child it retires, and a fresh one it creates.
    - [integrity]: a run whose every step is taken at a component of [U]
      leaves the fibers outside [U], the keys [U] does not declare and the
      old log entries as they were ([Integ]). [U] is a set of components
      closed under spawning and reactions: a plugin with its children.
    - [key_blame]: in any run whatever, a binding that changed was changed
      by a step of a fiber that declares its key.

    This bounds permission, not authority (Miller 2006): others may react
    to what [U] did to a key they share, by steps of their own. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress.
Import ListNotations.

Section Integrity.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Binding := (@Binding Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation inilog := (inilog Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation run_labels := (run_labels K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation Decl := (Decl K_eq_dec Σ prog).
  Local Notation Prov := (Prov Σ prog).
  Local Notation Declares := (Declares K_eq_dec Σ prog).

  (** ** One step, keys *)

  (** The four ways a step at fiber [n] (record [f]) changes the binding of
      [k]: an operation; the undo of one; a provision; its withdrawal. *)
  Inductive KeyMove (γ : State) (n : nat) (f : Fiber) (k : K) :
      option Binding -> option Binding -> Prop :=
  | km_op b a κ acc w s' g o :
      life f = Loading Σ (POp k a κ) acc w ->
      run a (next γ) (bst b) = Some (s', g, o) ->
      KeyMove γ n f k (Some b) (Some (mkBinding Σ (pid b) (owner b) s'))
  | km_undo b t g acc w z :
      life f = Unloading Σ (UOp Σ k (pid b) t g :: acc) w z ->
      KeyMove γ n f k (Some b) (Some (mkBinding Σ (pid b) (owner b) (g (bst b))))
  | km_provide s P acc w :
      life f = Loading Σ (PProvide k s P) acc w ->
      kmem K_eq_dec k (provs Σ (prog (fcomp f))) = true ->
      KeyMove γ n f k None (Some (mkBinding Σ (next γ) n s))
  | km_withdraw b acc w z :
      life f = Unloading Σ (UProv Σ k (pid b) :: acc) w z ->
      owner b = n ->
      kmem K_eq_dec k (provs Σ (prog (fcomp f))) = true ->
      KeyMove γ n f k (Some b) None.

  Theorem key_step (γ γ' : State) ℓ k :
    WF γ -> Decl γ -> step γ ℓ = Some γ' ->
    binds γ' k = binds γ k \/
    exists n f, fibers γ n = Some f /\ (ℓ = LStep n \/ ℓ = LUndo n) /\
      Declares f k /\ KeyMove γ n f k (binds γ k) (binds γ' k).
  Proof.
    intros W D H.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [Calculus.step] in H.
    5: { (* LStep *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [|P0 acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ n P0 w); [|discriminate]; injection H as <-.
      destruct P0 as [| |k0 a κ|k0 s P'|c P']; cbn [load_step].
      - left; reflexivity.
      - left; reflexivity.
      - match goal with |- context [match ?x with Some _ => _ | None => _ end] =>
          match x with binds _ _ => fail 1 | _ => destruct x as [p|] eqn:Hrp end end.
        2: left; reflexivity.
        destruct (binds γ k0) as [b0|] eqn:Hb0.
        2: left; reflexivity.
        destruct (Nat.eqb_spec (pid b0) p) as [Ep|]; [|left; reflexivity].
        destruct (run a (next γ) (bst b0)) as [[[s' g] o]|] eqn:Hr; [|left; reflexivity].
        cbn; unfold bupd, keqb.
        destruct (K_eq_dec k k0) as [->|]; [right | left; reflexivity].
        exists n, f; split; [exact Hn|]; split; [left; reflexivity|]; split.
        + apply (resolved_declares K_eq_dec Σ prog γ n f k0 W Hn).
          intros Hd; rewrite Hd in Hrp.
          destruct (Nat.eqb_spec (owner b0) n); [|discriminate].
          exists b0; auto.
        + rewrite Hb0; eapply km_op; eauto.
      - destruct (kmem K_eq_dec k0 (provs Σ (prog (fcomp f)))) eqn:Hk; [|left; reflexivity].
        destruct (binds γ k0) as [b0|] eqn:Hb0; [left; reflexivity|].
        cbn; unfold bupd, keqb.
        destruct (K_eq_dec k k0) as [->|]; [right | left; reflexivity].
        exists n, f; split; [exact Hn|]; split; [left; reflexivity|]; split; [right; exact Hk|].
        rewrite Hb0; eapply km_provide; eauto.
      - destruct (conflict K_eq_dec Σ prog γ c); left; reflexivity. }
    7: { (* LUndo *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      destruct u as [k0 p0 t0 g0|k0 p0|m0]; cbn [undo_step] in H.
      - destruct (binds γ k0) as [b0|] eqn:Hb0; [|injection H as <-; left; reflexivity].
        destruct (Nat.eqb_spec (pid b0) p0) as [<-|]; injection H as <-; [|left; reflexivity].
        cbn; unfold bupd, keqb.
        destruct (K_eq_dec k k0) as [->|]; [right | left; reflexivity].
        exists n, f; split; [exact Hn|]; split; [right; reflexivity|]; split.
        + apply (D n f Hn k0 (pid b0) t0 g0); rewrite Hl; left; reflexivity.
        + rewrite Hb0; eapply km_undo; eauto.
      - destruct (relied Σ γ n p0); [discriminate|].
        destruct (binds γ k0) as [b0|] eqn:Hb0; [|injection H as <-; left; reflexivity].
        destruct (Nat.eqb_spec (pid b0) p0) as [<-|]; injection H as <-; [|left; reflexivity].
        cbn; unfold bupd, keqb.
        destruct (K_eq_dec k k0) as [->|]; [right | left; reflexivity].
        assert (Ho : owner b0 = n).
        { destruct (wf_uprov K_eq_dec Σ prog γ W n f k0 (pid b0) Hn) as (b & Hb & _ & Ho).
          - rewrite Hl; left; reflexivity.
          - rewrite Hb0 in Hb; injection Hb as <-; exact Ho. }
        assert (Hk : kmem K_eq_dec k0 (provs Σ (prog (fcomp f))) = true).
        { destruct (wf_bind K_eq_dec Σ prog γ W k0 b0 Hb0) as (fo & Hfo & _ & Hk & _).
          rewrite Ho, Hn in Hfo; injection Hfo as <-; exact Hk. }
        exists n, f; split; [exact Hn|]; split; [right; reflexivity|]; split; [right; exact Hk|].
        rewrite Hb0; eapply km_withdraw; eauto.
      - destruct (fibers γ m0); [discriminate|]; injection H as <-; left; reflexivity. }
    all: left; repeat match type of H with
      | context [match ?e with _ => _ end] => destruct e; try discriminate
      end; injection H as <-; reflexivity.
  Qed.

  (** ** One step, fibers and logs *)

  (** The fiber a step is taken at; none for an insertion. *)
  Definition subject (ℓ : @Label C) : option nat :=
    match ℓ with
    | OInsert _ => None
    | ODispose n | OReset n | LBegin n | LStep n | LDivert n | LLeave n | LUndo n
    | LRetireChild n | LUnloaded n | LRemove n | OReact n _ | ORestart n => Some n
    end.

  (** What happens to the record of a fiber [m] already named: nothing;
      or the step is taken at [m]; or [m] is a child the subject [n]
      retires, and only its [disposed] mark changes. *)
  Theorem fiber_frame (γ γ' : State) ℓ m :
    step γ ℓ = Some γ' -> m < next γ ->
    fibers γ' m = fibers γ m \/
    subject ℓ = Some m \/
    exists n f g acc w z, ℓ = LRetireChild n /\ fibers γ n = Some f /\
      life f = Unloading Σ (USpawn Σ m :: acc) w z /\ fibers γ m = Some g /\
      fibers γ' m = Some (mkFiber Σ (fcomp g) (parent g) true (life g)).
  Proof.
    intros H Hm.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [Calculus.step subject] in *.
    9: { (* LRetireChild *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|[k0 p0 t0 g0|k0 p0|m0] acc] w z] eqn:Hl; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      unheld H.
      destruct (disposed g); [discriminate|]; injection H as <-.
      destruct (Nat.eq_dec m m0) as [->|Ne].
      - right; right; exists n, f, g, acc, w, z; repeat split; auto.
        cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity.
      - left; cbn; unfold fupd; rewrite (proj2 (Nat.eqb_neq m m0) Ne); reflexivity. }
    1: { destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
         left; cbn; unfold fupd; rewrite (proj2 (Nat.eqb_neq m (next γ))) by lia; reflexivity. }
    all: destruct (Nat.eq_dec m n) as [->|Ne]; try (right; left; reflexivity); left.
    all: assert (E : Nat.eqb m n = false) by (apply Nat.eqb_neq; exact Ne).
    all: assert (E' : Nat.eqb m (next γ) = false) by (apply Nat.eqb_neq; lia).
    all: unfold load_step, undo_step in H; cbv zeta in H.
    all: repeat match type of H with
      | context [match ?e with _ => _ end] => destruct e; try discriminate
      end; injection H as <-; cbn; unfold fupd; rewrite ?E, ?E'; reflexivity.
  Qed.

  Lemma logs_frame (γ γ' : State) ℓ :
    step γ ℓ = Some γ' ->
    next γ <= next γ' /\
    (forall t, t < next γ -> oplog γ' t = oplog γ t) /\
    (forall p, p < next γ -> inilog γ' p = inilog γ p).
  Proof.
    intros H.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [Calculus.step] in H;
      unfold load_step, undo_step in H; cbv zeta in H.
    all: repeat match type of H with
      | context [match ?e with _ => _ end] => destruct e; try discriminate
      end; injection H as <-; cbn; repeat split; try lia; intros x Hx;
      try rewrite (proj2 (Nat.eqb_neq x (next γ))) by lia; reflexivity.
  Qed.

  (** Where a fiber's name is new, the step inserted it or its subject
      spawned it. *)
  Lemma new_origin (γ γ' : State) ℓ m f' :
    WF γ -> Prov γ -> step γ ℓ = Some γ' ->
    fibers γ m = None -> fibers γ' m = Some f' ->
    ℓ = OInsert (fcomp f') \/
    exists n f, subject ℓ = Some n /\ fibers γ n = Some f /\
      Spawns Σ prog (fcomp f) (fcomp f').
  Proof.
    intros W PV H Hm Hm'.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [Calculus.step subject] in *.
    1: { destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
         cbn in Hm'; unfold fupd in Hm'; destruct (Nat.eqb m (next γ)); [|congruence].
         injection Hm' as <-; left; reflexivity. }
    all: right; destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; exists n, f.
    all: assert (E : Nat.eqb m n = false) by (apply Nat.eqb_neq; congruence).
    4: { (* LStep *)
      split; [reflexivity|]; split; [exact Hn|]; left.
      destruct (life f) as [|P0 acc w| |] eqn:Hl; try discriminate.
      pose proof (proj1 (pv_fib Σ prog γ PV n f Hn) P0 acc w Hl) as Hsub.
      destruct (may_step K_eq_dec Σ prog γ n P0 w); [|discriminate]; injection H as <-.
      destruct P0 as [| |k0 a κ|k0 s P'|c P']; cbn [load_step] in Hm'.
      5: { destruct (conflict K_eq_dec Σ prog γ c); cbn in Hm'; unfold fupd in Hm'; rewrite E in Hm';
             [congruence|].
           destruct (Nat.eqb m (next γ)); [|congruence]; injection Hm' as <-.
           apply (SpawnIn_Sub Σ c _ _ Hsub), spi_here. }
      all: repeat match type of Hm' with
        | context [match ?e with _ => _ end] =>
            destruct e
        end; cbn in Hm'; unfold fupd in Hm'; rewrite E in Hm'; congruence. }
    10: { (* OReact *)
      split; [reflexivity|]; split; [exact Hn|]; right.
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|] eqn:Hi; [|discriminate].
      destruct (disposed f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      cbn in Hm'; unfold fupd in Hm'; rewrite E in Hm'.
      destruct (Nat.eqb m (next γ)); [|congruence]; injection Hm' as <-.
      exact (nth_error_In _ _ Hi). }
    all: exfalso; unfold undo_step in H; cbv zeta in H.
    all: repeat match type of H with
      | context [match ?e with _ => _ end] => destruct e eqn:?; try discriminate
      end; injection H as <-; cbn in Hm'; unfold fupd in Hm'; rewrite ?E in Hm'; try congruence.
    all: destruct (Nat.eqb_spec m m0); congruence.
  Qed.

  (** A child recorded in an accumulator was recorded before the step, or
      is the fiber the step created. *)
  Lemma spawn_item (γ γ' : State) ℓ n f' m :
    step γ ℓ = Some γ' -> fibers γ' n = Some f' -> In (USpawn Σ m) (acc_of (life f')) ->
    (exists f, fibers γ n = Some f /\ fcomp f = fcomp f' /\ In (USpawn Σ m) (acc_of (life f))) \/
    (m = next γ /\ subject ℓ = Some n).
  Proof.
    intros H Hn' Hin.
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [Calculus.step subject] in *.
    1: { destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
         cbn in Hn'; unfold fupd in Hn'; destruct (Nat.eqb n (next γ));
           [injection Hn' as <-; destruct Hin | left; exists f'; auto]. }
    8: { (* LRetireChild *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|[k0 p0 t0 g0|k0 p0|m0] acc] w z]; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      unheld H.
      destruct (disposed g); [discriminate|]; injection H as <-.
      cbn in Hn'; unfold fupd in Hn'; left.
      destruct (Nat.eqb_spec n m0) as [->|]; [injection Hn' as <-; exists g | exists f']; auto. }
    all: destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
    all: unfold load_step, undo_step in H; cbv zeta in H.
    all: repeat match type of H with
      | context [match ?e with _ => _ end] => destruct e eqn:?; try discriminate
      end; injection H as <-; cbn in Hn'; unfold fupd in Hn'.
    all: destruct (Nat.eqb_spec n x) as [->|Ne]; try discriminate.
    all: try (destruct (Nat.eqb n (next γ)); [injection Hn' as <-; destruct Hin|]).
    all: try (left; exists f'; split; [exact Hn' | auto]; fail).
    all: injection Hn' as <-; cbn in Hin.
    all: try contradiction.
    all: try (destruct Hin as [[= ->]|Hin]; [right; split; reflexivity|]).
    all: try (destruct Hin as [Hin|Hin]; [discriminate Hin|]).
    all: left; match goal with
      | Hx : _ = Some ?ff, Hl : life ?ff = _ |- _ =>
          exists ff; split; [first [exact Hx | reflexivity]|]; split; [reflexivity|];
          rewrite Hl; cbn; tauto
      | Hl : life ?ff = _ |- _ =>
          exists ff; split; [reflexivity|]; split; [reflexivity|]; rewrite Hl; cbn; tauto
      | Hx : _ = Some ?ff |- _ => exists ff; split; [exact Hx|]; split; [reflexivity | exact Hin]
      end.
  Qed.

  (** ** Whole runs *)

  (** The invariants a run needs; all three hold in every state reachable
      from [init], with no hypothesis on the components or the services. *)
  Record IInv (γ : State) : Prop := {
    ii_wf : WF γ;
    ii_decl : Decl γ;
    ii_prov : Prov γ }.

  Lemma iinv_init : IInv (@init K Σ C).
  Proof.
    constructor; [apply wf_init | apply decl_init | apply prov_init].
  Qed.

  Lemma iinv_step γ γ' ℓ : IInv γ -> step γ ℓ = Some γ' -> IInv γ'.
  Proof.
    intros [W D P] H; constructor.
    - exact (preservation K_eq_dec Σ prog γ γ' ℓ W H).
    - exact (decl_step K_eq_dec Σ prog γ γ' ℓ W D H).
    - exact (prov_step K_eq_dec Σ prog γ γ' ℓ W P H).
  Qed.

  Lemma iinv_run γ γ' ls : IInv γ -> run_labels γ ls = Some γ' -> IInv γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ I H.
    - injection H as <-; exact I.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      exact (IH γ1 (iinv_step γ γ1 ℓ I Hs) H).
  Qed.

  Corollary iinv_reachable γ ls : run_labels (@init K Σ C) ls = Some γ -> IInv γ.
  Proof. exact (iinv_run _ γ ls iinv_init). Qed.

  (** Component [c] lists [k] among its dependencies or provisions
      ([Ordering.Declares], on components). *)
  Definition DeclC (c : C) (k : K) : Prop :=
    kmem K_eq_dec k (deps Σ (prog c)) = true \/
    kmem K_eq_dec k (provs Σ (prog c)) = true.

  (** In any run, a binding that changed was changed by a step of a fiber
      that declares its key. *)
  Theorem key_blame γ γ' ls k :
    IInv γ -> run_labels γ ls = Some γ' ->
    binds γ' k = binds γ k \/
    exists ls1 ℓ ls2 γ1 γ2 n f,
      ls = ls1 ++ ℓ :: ls2 /\ run_labels γ ls1 = Some γ1 /\ step γ1 ℓ = Some γ2 /\
      fibers γ1 n = Some f /\ (ℓ = LStep n \/ ℓ = LUndo n) /\
      DeclC (fcomp f) k /\ KeyMove γ1 n f k (binds γ1 k) (binds γ2 k).
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn [Calculus.run_labels]; intros γ I H.
    - injection H as <-; left; reflexivity.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      destruct (key_step γ γ1 ℓ k (ii_wf _ I) (ii_decl _ I) Hs) as [E|(n & f & Hn & Hl & Hd & HM)].
      + destruct (IH γ1 (iinv_step γ γ1 ℓ I Hs) H)
          as [E'|(ls1 & ℓ' & ls2 & γa & γb & n & f & -> & H1 & H2 & Rest)].
        * left; congruence.
        * right; exists (ℓ :: ls1), ℓ', ls2, γa, γb, n, f.
          split; [reflexivity|]; split; [cbn; rewrite Hs; exact H1|]; split; [exact H2 | exact Rest].
      + right; exists [], ℓ, ls, γ, γ1, n, f.
        split; [reflexivity|]; split; [reflexivity|]; split; [exact Hs|].
        split; [exact Hn|]; split; [exact Hl|]; split; [exact Hd | exact HM].
  Qed.

  (** *** Runs taken by a plugin *)
  Section Plugin.
    (** The components of a plugin: closed under what they spawn and the
        handlers they run. *)
    Variable U : C -> Prop.
    Hypothesis HU : forall c c', U c -> Spawns Σ prog c c' -> U c'.

    (** The step is taken at a fiber of [U], or inserts one. *)
    Definition StepOf (γ : State) (ℓ : @Label C) : Prop :=
      match ℓ with
      | OInsert c => U c
      | _ => exists n f, subject ℓ = Some n /\ fibers γ n = Some f /\ U (fcomp f)
      end.

    Inductive RunOf : State -> State -> Prop :=
    | ro_nil γ : RunOf γ γ
    | ro_cons γ ℓ γ1 γ' :
        StepOf γ ℓ -> step γ ℓ = Some γ1 -> RunOf γ1 γ' -> RunOf γ γ'.

    (** What a plugin may do to a state. *)
    Record Integ (γ γ' : State) : Prop := {
      (** a fiber outside [U] keeps its whole record, and a name that was
          free stays free *)
      ig_fib : forall m, m < next γ ->
        (forall f, fibers γ m = Some f -> ~ U (fcomp f)) -> fibers γ' m = fibers γ m;
      (** a fiber that stays keeps its component *)
      ig_comp : forall m f f', m < next γ -> fibers γ m = Some f -> fibers γ' m = Some f' -> fcomp f' = fcomp f;
      (** new fibers belong to [U] *)
      ig_new : forall m f', next γ <= m -> fibers γ' m = Some f' -> U (fcomp f');
      (** a key no component of [U] declares keeps its binding: whether it
          is bound, under which pid, by whom, and its state *)
      ig_bind : forall k, (forall c, U c -> ~ DeclC c k) -> binds γ' k = binds γ k;
      (** the counter grows, and old log entries stay *)
      ig_next : next γ <= next γ';
      ig_op : forall t, t < next γ -> oplog γ' t = oplog γ t;
      ig_ini : forall p, p < next γ -> inilog γ' p = inilog γ p }.

    Lemma integ_refl γ : WF γ -> Integ γ γ.
    Proof.
      intros W; constructor; auto; try congruence.
      intros m f' Hm H; pose proof (wf_names _ _ _ _ W m f' H); lia.
    Qed.

    Lemma integ_trans γ1 γ2 γ3 : Integ γ1 γ2 -> Integ γ2 γ3 -> Integ γ1 γ3.
    Proof.
      intros [F1 C1 N1 B1 X1 O1 I1] [F2 C2 N2 B2 X2 O2 I2]; constructor.
      - intros m Hm Hout; rewrite <- (F1 m Hm Hout); apply F2; [lia|].
        rewrite (F1 m Hm Hout); exact Hout.
      - intros m f f'' Hm H H''.
        destruct (fibers γ2 m) as [f'|] eqn:H'.
        + rewrite (C2 m f' f'' ltac:(lia) H' H''); exact (C1 m f f' Hm H H').
        + rewrite F2 in H''; [congruence | lia | intros; congruence].
      - intros m f'' Hm H''; destruct (Nat.lt_ge_cases m (next γ2)) as [L|L]; [|exact (N2 m f'' L H'')].
        destruct (fibers γ2 m) as [f'|] eqn:H'.
        + rewrite (C2 m f' f'' L H' H''); exact (N1 m f' Hm H').
        + rewrite F2 in H''; [congruence | exact L | intros; congruence].
      - intros k Hk; rewrite (B2 k Hk); exact (B1 k Hk).
      - lia.
      - intros t Ht; rewrite O2 by lia; exact (O1 t Ht).
      - intros p Hp; rewrite I2 by lia; exact (I1 p Hp).
    Qed.

    (** Children of [U]'s fibers are in [U]. *)
    Definition Fam (γ : State) : Prop :=
      forall n f m fm, fibers γ n = Some f -> U (fcomp f) ->
        In (USpawn Σ m) (acc_of (life f)) -> fibers γ m = Some fm -> U (fcomp fm).

    Lemma fam_init : Fam (@init K Σ C).
    Proof. intros n f m fm H; discriminate H. Qed.

    Lemma subject_in γ ℓ n f :
      StepOf γ ℓ -> subject ℓ = Some n -> fibers γ n = Some f -> U (fcomp f).
    Proof.
      intros S Hs Hn; destruct ℓ; cbn in S, Hs; try discriminate;
        destruct S as (n' & f' & E & Hf & Hu); rewrite Hs in E; injection E as <-;
        rewrite Hn in Hf; injection Hf as <-; exact Hu.
    Qed.

    Lemma fam_step γ γ' ℓ : IInv γ -> Fam γ -> step γ ℓ = Some γ' -> Fam γ'.
    Proof.
      intros I F H n f' m fm' Hn' Hu Hin Hm'.
      pose proof (ii_wf _ I) as W.
      destruct (spawn_item γ γ' ℓ n f' m H Hn' Hin) as [(f & Hn & Ec & Hin0)|[-> Hs]].
      - destruct (fibers γ m) as [fm|] eqn:Hm.
        + rewrite (proj1 (fiber_step K_eq_dec Σ prog γ γ' ℓ m fm fm' W H Hm Hm')).
          apply (F n f m fm Hn); [rewrite Ec; exact Hu | exact Hin0 | exact Hm].
        + exfalso; destruct (new_fiber K_eq_dec Σ prog γ γ' ℓ m fm' W H Hm Hm') as [-> _].
          pose proof (wf_spawn_lt K_eq_dec Σ prog γ W n f _ Hn Hin0); lia.
      - pose proof (fresh_none K_eq_dec Σ prog γ W) as Hfr.
        destruct (new_origin γ γ' ℓ _ fm' W (ii_prov _ I) H Hfr Hm') as [->|(n0 & f0 & Hs0 & Hn0 & HS)];
          [discriminate Hs|].
        rewrite Hs in Hs0; injection Hs0 as <-.
        apply (HU (fcomp f0) _); [|exact HS].
        rewrite <- (proj1 (fiber_step K_eq_dec Σ prog γ γ' ℓ n f0 f' W H Hn0 Hn')); exact Hu.
    Qed.

    Theorem integ_step γ γ' ℓ :
      IInv γ -> Fam γ -> StepOf γ ℓ -> step γ ℓ = Some γ' -> Integ γ γ'.
    Proof.
      intros I F S H; destruct (logs_frame γ γ' ℓ H) as (X & O & Ini).
      constructor; auto.
      - intros m Hm Hout.
        destruct (fiber_frame γ γ' ℓ m H Hm) as [E|[Hs|(n & f & g & acc & w & z & -> & Hn & Hl & Hg & _)]].
        + exact E.
        + exfalso; destruct ℓ; cbn in S, Hs; try discriminate;
            injection Hs as ->; destruct S as (n' & f & [= <-] & Hf & Hu); exact (Hout f Hf Hu).
        + exfalso; destruct S as (n' & f' & [= <-] & Hf & Hu); rewrite Hn in Hf; injection Hf as <-.
          apply (Hout g Hg), (F n f m g Hn Hu); [rewrite Hl; left; reflexivity | exact Hg].
      - intros m f f' _ Hm Hm'.
        exact (proj1 (fiber_step K_eq_dec Σ prog γ γ' ℓ m f f' (ii_wf _ I) H Hm Hm')).
      - intros m f' Hm H'.
        destruct (fibers γ m) as [f|] eqn:E; [pose proof (wf_names _ _ _ _ (ii_wf _ I) m f E); lia|].
        destruct (new_origin γ γ' ℓ m f' (ii_wf _ I) (ii_prov _ I) H E H')
          as [->|(n & f0 & Hs & Hn & HS)]; [exact S|].
        exact (HU _ _ (subject_in γ ℓ n f0 S Hs Hn) HS).
      - intros k Hk.
        destruct (key_step γ γ' ℓ k (ii_wf _ I) (ii_decl _ I) H) as [E|(n & f & Hn & Hl & Hd & _)];
          [exact E | exfalso].
        assert (Hu : U (fcomp f)).
        { destruct Hl as [-> | ->]; destruct S as (n' & f' & [= <-] & Hf & Hu);
            rewrite Hn in Hf; injection Hf as <-; exact Hu. }
        exact (Hk _ Hu Hd).
    Qed.

    (** Integrity of a plugin: a run taken by [U] changes nothing outside
        [U] but the keys [U] declares. *)
    Theorem integrity γ γ' : IInv γ -> Fam γ -> RunOf γ γ' -> Integ γ γ'.
    Proof.
      intros I F R; revert I F; induction R as [γ|γ ℓ γ1 γ' S H R IH]; intros I F.
      - exact (integ_refl γ (ii_wf _ I)).
      - apply (integ_trans γ γ1 γ').
        + exact (integ_step γ γ1 ℓ I F S H).
        + exact (IH (iinv_step γ γ1 ℓ I H) (fam_step γ γ1 ℓ I F H)).
    Qed.

    Lemma fam_reachable γ ls : run_labels (@init K Σ C) ls = Some γ -> Fam γ.
    Proof.
      assert (G : forall ls γ0 γ1, IInv γ0 -> Fam γ0 -> run_labels γ0 ls = Some γ1 -> Fam γ1).
      { induction ls0 as [|ℓ ls0 IH]; cbn; intros γ0 γ1 I F H.
        - injection H as <-; exact F.
        - destruct (step γ0 ℓ) as [γ2|] eqn:Hs; [|discriminate].
          exact (IH γ2 γ1 (iinv_step γ0 γ2 ℓ I Hs) (fam_step γ0 γ2 ℓ I F Hs) H). }
      exact (G ls _ γ iinv_init fam_init).
    Qed.

    (** From any reachable state; the run to it may be anybody's. *)
    Corollary integrity_reachable ls γ γ' :
      run_labels (@init K Σ C) ls = Some γ -> RunOf γ γ' -> Integ γ γ'.
    Proof.
      intros H; exact (integrity γ γ' (iinv_reachable γ ls H) (fam_reachable γ ls H)).
    Qed.
  End Plugin.
End Integrity.
