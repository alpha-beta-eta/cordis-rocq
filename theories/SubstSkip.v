(** * Substitutability with skipped private steps (docs/PROPERTIES.md, P1, S1)

    [Subst.v] relates two catalogs whose bodies have the same shape, step
    for step. Here a body may also take operations the other does not
    ([ProgS]: [PS_SkipL], [PS_SkipR]), on a key the fiber provided earlier
    in the same episode and does not depend on: it reaches the key as its
    owner, and no one else does. A skipped operation never fails, and it
    and its inverse leave the relation with the other side's state in
    place ([SkipL], [SkipR]); its undo item sits on one side only
    ([AccS]).

    A skipped step draws a token on one side only, so every later name
    differs between the sides. The relation therefore carries a partial
    bijection [β] between names drawn at corresponding steps (fibers and
    pids; tokens stay out, and related operations accept any two tokens:
    [OpR]). Derived notions that scan every name ([relied], [has_child],
    [conflict]) are transported through [β] ([names_S]).

    - [step_sim]: a step of the left catalog is matched by some internal
      steps of the right ([Internal]: any [LStep] or [LUndo]; those taken
      to catch up are the skipped operations), then either nothing (the left step was
      itself a skip) or one step under a corresponding label ([LabelR]),
      with [β] extended by the names both drew. Leroy's star diagram.
    - [run_sim], [subst_skip]: every execution of the left catalog is
      matched by one of the right, with related end states and label lists
      that correspond once internal labels are dropped ([TraceR]).
    - [subst_skip_back]: the other direction, by flipping the relations
      ([comps_flip]).
    - [subst_one_skip]: replacing one row, the other rows on public keys
      ([Pub]).
    - [rel_nofailed], [rel_indist]: related states fail at once, and their
      public keys are indistinguishable to every observer.

    - [rel_settled]: [settled] holds on both sides at once; it admits only
      Inactive and Active fibers, which owe nothing.
    - [catch_up]: [quiet] does not hold at once (the right side may still
      owe undo items of skipped operations), but when the left side is
      quiet the right one becomes quiet by internal steps alone, still
      related. [subst_skip_quiet] puts it together: a left execution
      ending quiet is matched by a right one ending quiet.

    The invariant [Preservation.WF] of each side supplies the ownership of
    a skipped key ([owned]).

    S2, reads: [PS_ReadL], [PS_ReadR] drop a pure read ([SkipL], [SkipR])
    on any key, the fiber's dependencies included, when the other side's
    next step is an operation on the same key. The read may fail, but
    then the other side's operation fails too: both resolve the key the
    same way ([resolve_op_S]), and a skip succeeds once the key resolves.

    S2, provides: the solo keys [G] are bound on each side alone. Every
    provide of one is skipped ([PS_ProvL], [PS_ProvR]), and so is every
    operation on one; no component depends on one ([CompS]). So one side
    may provide a private key the other never provides. The relation asks
    of a solo binding only that its state be related to some state of the
    other side and that its pid be outside [β] ([BindR]); the undo item
    sits on one side ([AS_provL], [AS_provR]). Nobody resolves such a pid
    ([relied_free1]), so the item never holds a fiber up ([held_S], under
    [FreeL], [FreeR], which [WF] supplies: [free_of1]). The episode's
    provided keys are tracked per side ([HOK]): a solo provide succeeds
    because only its fiber may provide the key, and has not yet
    ([unbound]). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus.
From Cordis Require Preservation Confluence Observe Subst.
Import ListNotations.

Section Skip.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop).
  Context (G : K -> bool).
  Context (prog1 prog2 : C -> @Component K Σ C).

  Local Notation S := (St Σ).
  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Binding := (@Binding Σ).
  Local Notation Component := (@Component K Σ C).
  Local Notation Label := (@Label C).
  Local Notation View := (@View K).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation comp := (comp Σ).
  Local Notation parent := (parent Σ).
  Local Notation disposed := (disposed Σ).
  Local Notation life := (life Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation bst := (bst Σ).
  Local Notation deps := (deps Σ).
  Local Notation provs := (provs Σ).
  Local Notation body := (body Σ).
  Local Notation reacts := (reacts Σ).

  Definition optR {A B : Type} (P : A -> B -> Prop) (x : option A) (y : option B) : Prop :=
    match x, y with
    | Some a, Some b => P a b
    | None, None => True
    | _, _ => False
    end.

  (** ** Related and skipped operations

      A skipped step draws a token on one side only, so every later token
      differs: related operations are compared under any two tokens. *)
  Definition FunR (k : K) (g1 g2 : S -> S) : Prop :=
    forall s1 s2, R k s1 s2 -> R k (g1 s1) (g2 s2).

  Definition OpR (k : K) (a1 a2 : Op Σ) : Prop :=
    forall t1 t2 s1 s2, R k s1 s2 ->
      match run a1 t1 s1, run a2 t2 s2 with
      | None, None => True
      | Some (x1, g1, o1), Some (x2, g2, o2) => R k x1 x2 /\ FunR k g1 g2 /\ O k o1 o2
      | _, _ => False
      end.

  (** An operation the left side runs alone: it succeeds, and it and its
      inverse leave the relation with the right side's state in place. *)
  Definition SkipL (k : K) (a : Op Σ) : Prop :=
    forall t s1 s2, R k s1 s2 -> exists x1 g1 o1,
      run a t s1 = Some (x1, g1, o1) /\ R k x1 s2 /\ (forall u1 u2, R k u1 u2 -> R k (g1 u1) u2).

  Definition SkipR (k : K) (a : Op Σ) : Prop :=
    forall t s1 s2, R k s1 s2 -> exists x2 g2 o2,
      run a t s2 = Some (x2, g2, o2) /\ R k s1 x2 /\ (forall u1 u2, R k u1 u2 -> R k u1 (g2 u2)).

  (** [D], [Pr]: the component's dependencies and provisions. [H1], [H2]:
      the keys each side has provided so far in this episode. A skipped
      operation is on a key its side provided, outside [D]: the fiber
      reaches it as its owner, and nobody else does.

      [G] (S2): solo keys, bound on one side only. Every provide of a solo
      key is skipped ([PS_ProvL], [PS_ProvR]), and so is every operation
      on it; no component depends on one ([CompS]). *)
  Inductive ProgS (D Pr : list K) : (K -> Prop) -> (K -> Prop) -> Prog -> Prog -> Prop :=
  | PS_Done H1 H2 : ProgS D Pr H1 H2 PDone PDone
  | PS_Fail H1 H2 : ProgS D Pr H1 H2 PFail PFail
  | PS_Op H1 H2 k a1 a2 κ1 κ2 :
      G k = false -> OpR k a1 a2 -> (forall o1 o2, O k o1 o2 -> ProgS D Pr H1 H2 (κ1 o1) (κ2 o2)) ->
      ProgS D Pr H1 H2 (POp k a1 κ1) (POp k a2 κ2)
  | PS_Provide H1 H2 k s1 s2 P1 P2 :
      G k = false -> R k s1 s2 ->
      ProgS D Pr (fun k' => k' = k \/ H1 k') (fun k' => k' = k \/ H2 k') P1 P2 ->
      ProgS D Pr H1 H2 (PProvide k s1 P1) (PProvide k s2 P2)
  | PS_Spawn H1 H2 c P1 P2 : ProgS D Pr H1 H2 P1 P2 -> ProgS D Pr H1 H2 (PSpawn c P1) (PSpawn c P2)
  | PS_SkipL H1 H2 k a κ P2 :
      H1 k -> ~ In k D -> SkipL k a -> (forall o, ProgS D Pr H1 H2 (κ o) P2) ->
      ProgS D Pr H1 H2 (POp k a κ) P2
  | PS_SkipR H1 H2 k a P1 κ :
      H2 k -> ~ In k D -> SkipR k a -> (forall o, ProgS D Pr H1 H2 P1 (κ o)) ->
      ProgS D Pr H1 H2 P1 (POp k a κ)
  (** S2: an operation that leaves the state related ([SkipL]: a read, up
      to [R k]) on any key, when the other side's next step is an
      operation on the same key. Both resolve the key the same way, so the
      read fails exactly when that operation would: then the two fail
      together. *)
  | PS_ReadL H1 H2 k a κ a2 κ2 :
      G k = false -> SkipL k a -> (forall o, ProgS D Pr H1 H2 (κ o) (POp k a2 κ2)) ->
      ProgS D Pr H1 H2 (POp k a κ) (POp k a2 κ2)
  | PS_ReadR H1 H2 k a1 κ1 a κ :
      G k = false -> SkipR k a -> (forall o, ProgS D Pr H1 H2 (POp k a1 κ1) (κ o)) ->
      ProgS D Pr H1 H2 (POp k a1 κ1) (POp k a κ)
  (** S2: a provide of a solo key, on one side. It succeeds: the key is
      the component's, and this side has not provided it yet. *)
  | PS_ProvL H1 H2 k s P1 P2 :
      G k = true -> In k Pr -> ~ H1 k -> (exists s2, R k s s2) ->
      ProgS D Pr (fun k' => k' = k \/ H1 k') H2 P1 P2 ->
      ProgS D Pr H1 H2 (PProvide k s P1) P2
  | PS_ProvR H1 H2 k s P1 P2 :
      G k = true -> In k Pr -> ~ H2 k -> (exists s1, R k s1 s) ->
      ProgS D Pr H1 (fun k' => k' = k \/ H2 k') P1 P2 ->
      ProgS D Pr H1 H2 P1 (PProvide k s P2).

  Definition CompS (c1 c2 : Component) : Prop :=
    deps c1 = deps c2 /\ provs c1 = provs c2 /\ reacts c1 = reacts c2 /\
    ProgS (deps c1) (provs c1) (fun _ => False) (fun _ => False) (body c1) (body c2) /\
    (forall k, In k (deps c1) -> G k = false).

  Lemma progs_weaken D Pr H1 H2 P1 P2 : ProgS D Pr H1 H2 P1 P2 ->
    forall H1' H2', (forall k, H1 k <-> H1' k) -> (forall k, H2 k <-> H2' k) -> ProgS D Pr H1' H2' P1 P2.
  Proof.
    induction 1 as [H1 H2|H1 H2|H1 H2 k a1 a2 κ1 κ2 Hg Ha _ IH|H1 H2 k s1 s2 P1 P2 Hg Hs _ IH|H1 H2 c P1 P2 _ IH
                   |H1 H2 k a κ P2 Hk Hd Hsk _ IH|H1 H2 k a P1 κ Hk Hd Hsk _ IH
                   |H1 H2 k a κ a2 κ2 Hg Hsk _ IH|H1 H2 k a1 κ1 a κ Hg Hsk _ IH
                   |H1 H2 k s P1 P2 Hg Hin Hn Hs _ IH|H1 H2 k s P1 P2 Hg Hin Hn Hs _ IH];
      intros H1' H2' E1 E2.
    - constructor.
    - constructor.
    - constructor; auto.
    - constructor; auto; apply IH; intros k'; [rewrite E1 | rewrite E2]; tauto.
    - constructor; auto.
    - apply PS_SkipL; auto; apply E1, Hk.
    - apply PS_SkipR; auto; apply E2, Hk.
    - apply PS_ReadL; auto.
    - apply PS_ReadR; auto.
    - apply PS_ProvL; auto; [rewrite <- E1; exact Hn|]; apply IH; auto; intros k'; rewrite E1; tauto.
    - apply PS_ProvR; auto; [rewrite <- E2; exact Hn|]; apply IH; auto; intros k'; rewrite E2; tauto.
  Qed.

  (** ** Renaming

      [β] relates names drawn on the two sides by corresponding steps:
      fiber names and pids. Tokens stay out of it: they are read only by
      [run], under which related operations accept any two tokens. The
      pid of a solo binding stays out too. *)
  Definition UndoS (β : nat -> nat -> Prop) (u1 u2 : Undo) : Prop :=
    match u1, u2 with
    | UOp _ k1 p1 _ g1, UOp _ k2 p2 _ g2 => k1 = k2 /\ β p1 p2 /\ FunR k1 g1 g2 /\ G k1 = false
    | UProv _ k1 p1, UProv _ k2 p2 => k1 = k2 /\ β p1 p2 /\ G k1 = false
    | USpawn _ m1, USpawn _ m2 => β m1 m2
    | _, _ => False
    end.

  (** Undo items of skipped operations and provides sit on one side only. *)
  Inductive AccS (β : nat -> nat -> Prop) : list Undo -> list Undo -> Prop :=
  | AS_nil : AccS β [] []
  | AS_cons u1 u2 a1 a2 : UndoS β u1 u2 -> AccS β a1 a2 -> AccS β (u1 :: a1) (u2 :: a2)
  | AS_skipL k p t g a1 a2 :
      (forall u1 u2, R k u1 u2 -> R k (g u1) u2) -> AccS β a1 a2 -> AccS β (UOp Σ k p t g :: a1) a2
  | AS_skipR k p t g a1 a2 :
      (forall u1 u2, R k u1 u2 -> R k u1 (g u2)) -> AccS β a1 a2 -> AccS β a1 (UOp Σ k p t g :: a2)
  | AS_provL k p a1 a2 : G k = true -> AccS β a1 a2 -> AccS β (UProv Σ k p :: a1) a2
  | AS_provR k p a1 a2 : G k = true -> AccS β a1 a2 -> AccS β a1 (UProv Σ k p :: a2).

  Definition ViewR (β : nat -> nat -> Prop) (w1 w2 : View) : Prop :=
    Forall2 (fun x y => fst x = fst y /\ β (snd x) (snd y)) w1 w2.

  Definition HasProv (a : list Undo) (k : K) : Prop := exists p, In (UProv Σ k p) a.

  (** The episode's provided keys, against the undo lists: each side holds
      a provide item for every key it provided, and provided every solo
      key it holds an item for. *)
  Definition HOK (a1 a2 : list Undo) (H1 H2 : K -> Prop) : Prop :=
    (forall k, H1 k -> HasProv a1 k) /\ (forall k, H2 k -> HasProv a2 k) /\
    (forall k, G k = true -> HasProv a1 k -> H1 k) /\ (forall k, G k = true -> HasProv a2 k -> H2 k).

  Definition LifeS (β : nat -> nat -> Prop) (cp : Component) (l1 l2 : Life) : Prop :=
    match l1, l2 with
    | Inactive _ z1, Inactive _ z2 => z1 = z2
    | Loading _ P1 a1 w1, Loading _ P2 a2 w2 =>
        (exists H1 H2, ProgS (deps cp) (provs cp) H1 H2 P1 P2 /\ HOK a1 a2 H1 H2) /\
        AccS β a1 a2 /\ ViewR β w1 w2
    | Active _ a1 w1, Active _ a2 w2 => AccS β a1 a2 /\ ViewR β w1 w2
    | Unloading _ a1 w1 z1, Unloading _ a2 w2 z2 => AccS β a1 a2 /\ ViewR β w1 w2 /\ z1 = z2
    | _, _ => False
    end.

  Definition FibS (β : nat -> nat -> Prop) (f1 f2 : Fiber) : Prop :=
    comp f1 = comp f2 /\ optR β (parent f1) (parent f2) /\ disposed f1 = disposed f2 /\
    LifeS β (prog1 (comp f1)) (life f1) (life f2).

  Definition BindS (β : nat -> nat -> Prop) (k : K) (b1 b2 : Binding) : Prop :=
    β (pid b1) (pid b2) /\ β (owner b1) (owner b2) /\ R k (bst b1) (bst b2).

  (** A solo binding: its state is related to some state of the other
      side, and its pid is outside [β]. *)
  Definition SoloL (β : nat -> nat -> Prop) (k : K) (o : option Binding) : Prop :=
    match o with
    | Some b => (exists s, R k (bst b) s) /\ forall q, ~ β (pid b) q
    | None => True
    end.

  Definition SoloR (β : nat -> nat -> Prop) (k : K) (o : option Binding) : Prop :=
    match o with
    | Some b => (exists s, R k s (bst b)) /\ forall q, ~ β q (pid b)
    | None => True
    end.

  Definition BindR (β : nat -> nat -> Prop) (k : K) (o1 o2 : option Binding) : Prop :=
    if G k then SoloL β k o1 /\ SoloR β k o2 else optR (BindS β k) o1 o2.

  (** [oplog] and [inilog] are ghost records and are left out. *)
  Record Rel (β : nat -> nat -> Prop) (γ1 γ2 : State) : Prop := {
    r_fun : forall a b b', β a b -> β a b' -> b = b';
    r_inj : forall a a' b, β a b -> β a' b -> a = a';
    r_lt : forall a b, β a b -> a < next γ1 /\ b < next γ2;
    r_dom1 : forall n f, fibers γ1 n = Some f -> exists m, β n m;
    r_dom2 : forall m f, fibers γ2 m = Some f -> exists n, β n m;
    r_fib : forall n m, β n m -> optR (FibS β) (fibers γ1 n) (fibers γ2 m);
    r_bind : forall k, BindR β k (binds γ1 k) (binds γ2 k);
    r_glt1 : forall k b, G k = true -> binds γ1 k = Some b -> pid b < next γ1;
    r_glt2 : forall k b, G k = true -> binds γ2 k = Some b -> pid b < next γ2
  }.

  Definition empty : nat -> nat -> Prop := fun _ _ => False.

  Lemma rel_init : Rel empty (@init K Σ C) (@init K Σ C).
  Proof.
    split; cbn; intros; try contradiction; try discriminate.
    unfold BindR; destruct (G k); cbn; auto.
  Qed.

  Lemma rel_bind_ng β γ1 γ2 k : Rel β γ1 γ2 -> G k = false -> optR (BindS β k) (binds γ1 k) (binds γ2 k).
  Proof. intros H Hg; pose proof (r_bind _ _ _ H k) as Hb; unfold BindR in Hb; rewrite Hg in Hb; exact Hb. Qed.

  Lemma rel_bind_g β γ1 γ2 k : Rel β γ1 γ2 -> G k = true -> SoloL β k (binds γ1 k) /\ SoloR β k (binds γ2 k).
  Proof. intros H Hg; pose proof (r_bind _ _ _ H k) as Hb; unfold BindR in Hb; rewrite Hg in Hb; exact Hb. Qed.

  (** ** Monotonicity in [β] *)
  Definition Incl (β β' : nat -> nat -> Prop) : Prop := forall a b, β a b -> β' a b.

  Lemma optR_mono {A B : Type} (P P' : A -> B -> Prop) x y :
    (forall a b, P a b -> P' a b) -> optR P x y -> optR P' x y.
  Proof. destruct x, y; cbn; auto. Qed.

  Lemma undos_mono β β' u1 u2 : Incl β β' -> UndoS β u1 u2 -> UndoS β' u1 u2.
  Proof. intros I; destruct u1, u2; cbn; intuition. Qed.

  Lemma accs_mono β β' a1 a2 : Incl β β' -> AccS β a1 a2 -> AccS β' a1 a2.
  Proof.
    intros I; induction 1; [constructor | apply AS_cons | apply AS_skipL | apply AS_skipR | apply AS_provL | apply AS_provR]; auto.
    eapply undos_mono; eauto.
  Qed.

  Lemma viewr_mono β β' w1 w2 : Incl β β' -> ViewR β w1 w2 -> ViewR β' w1 w2.
  Proof.
    intros I; unfold ViewR; induction 1; constructor; auto; intuition.
  Qed.

  Lemma lifes_mono β β' D l1 l2 : Incl β β' -> LifeS β D l1 l2 -> LifeS β' D l1 l2.
  Proof.
    intros I; destruct l1, l2; cbn; try tauto;
      intuition (eauto using accs_mono, viewr_mono).
  Qed.

  Lemma fibs_mono β β' f1 f2 : Incl β β' -> FibS β f1 f2 -> FibS β' f1 f2.
  Proof.
    intros I (Hc & Hp & Hd & Hl); repeat split; auto.
    - eapply optR_mono; [exact I | exact Hp].
    - eapply lifes_mono; eauto.
  Qed.

  Lemma binds_mono β β' k b1 b2 : Incl β β' -> BindS β k b1 b2 -> BindS β' k b1 b2.
  Proof. intros I (? & ? & ?); repeat split; auto. Qed.

  (** ** Derived notions agree up to [β] *)
  Lemma existsb_iff {A : Type} (f g : A -> bool) l1 l2 :
    (existsb f l1 = true <-> existsb g l2 = true) -> existsb f l1 = existsb g l2.
  Proof.
    intros H; destruct (existsb f l1), (existsb g l2); auto.
    - symmetry; apply H; reflexivity.
    - apply H; reflexivity.
  Qed.

  (** The provide items of solo keys in an undo list carry pids outside
      [β]: nobody resolves them. *)
  Definition FreeL (β : nat -> nat -> Prop) (a : list Undo) : Prop :=
    forall k p, In (UProv Σ k p) a -> G k = true -> forall q, ~ β p q.

  Definition FreeR (β : nat -> nat -> Prop) (a : list Undo) : Prop :=
    forall k p, In (UProv Σ k p) a -> G k = true -> forall q, ~ β q p.

  Lemma free_tail1 β u a : FreeL β (u :: a) -> FreeL β a.
  Proof. intros F k p Hin; apply F; right; exact Hin. Qed.

  Lemma free_tail2 β u a : FreeR β (u :: a) -> FreeR β a.
  Proof. intros F k p Hin; apply F; right; exact Hin. Qed.

  Section Derived.
    Context (β : nat -> nat -> Prop) (γ1 γ2 : State) (H : Rel β γ1 γ2).

    Lemma beq a b a' b' : β a b -> β a' b' -> Nat.eqb a a' = Nat.eqb b b'.
    Proof.
      intros H1 H2; destruct (Nat.eqb_spec a a') as [<-|Ha], (Nat.eqb_spec b b') as [<-|Hb]; auto.
      - exfalso; apply Hb; exact (r_fun _ _ _ H _ _ _ H1 H2).
      - exfalso; apply Ha; exact (r_inj _ _ _ H _ _ _ H1 H2).
    Qed.

    Lemma names_S (F1 F2 : nat -> bool) :
      (forall n, fibers γ1 n = None -> F1 n = false) ->
      (forall m, fibers γ2 m = None -> F2 m = false) ->
      (forall n m, β n m -> F1 n = F2 m) ->
      existsb F1 (names Σ γ1) = existsb F2 (names Σ γ2).
    Proof.
      intros N1 N2 HF; apply existsb_iff; unfold names; split; intros E;
        apply existsb_exists in E as (x & _ & Ex); apply existsb_exists.
      - destruct (fibers γ1 x) as [f|] eqn:Ef; [|rewrite (N1 x Ef) in Ex; discriminate].
        destruct (r_dom1 _ _ _ H x f Ef) as [m Hm]; exists m; split.
        + apply in_seq; pose proof (r_lt _ _ _ H _ _ Hm); lia.
        + rewrite <- (HF _ _ Hm); exact Ex.
      - destruct (fibers γ2 x) as [f|] eqn:Ef; [|rewrite (N2 x Ef) in Ex; discriminate].
        destruct (r_dom2 _ _ _ H x f Ef) as [n Hn]; exists n; split.
        + apply in_seq; pose proof (r_lt _ _ _ H _ _ Hn); lia.
        + rewrite (HF _ _ Hn); exact Ex.
    Qed.

    Lemma life_shape_S D l1 l2 : LifeS β D l1 l2 ->
      is_active Σ l1 = is_active Σ l2 /\ is_installed Σ l1 = is_installed Σ l2.
    Proof. destruct l1, l2; cbn; intros Hl; try contradiction; auto. Qed.

    Lemma view_of_S D l1 l2 : LifeS β D l1 l2 -> ViewR β (view_of Σ l1) (view_of Σ l2).
    Proof. destruct l1, l2; cbn; intros Hl; try contradiction; try constructor; tauto. Qed.

    Lemma visible_S k : G k = false -> optR β (visible Σ γ1 k) (visible Σ γ2 k).
    Proof.
      intros Hg; unfold visible; pose proof (rel_bind_ng _ _ _ k H Hg) as Hb.
      destruct (binds γ1 k) as [b1|], (binds γ2 k) as [b2|]; cbn in Hb; try contradiction; [|exact I].
      destruct Hb as (Hp & Ho & _).
      pose proof (r_fib _ _ _ H _ _ Ho) as Hf.
      destruct (fibers γ1 (owner b1)) as [f1|], (fibers γ2 (owner b2)) as [f2|]; cbn in Hf;
        try contradiction; [|exact I].
      destruct Hf as (_ & _ & _ & Hl); destruct (life_shape_S _ _ _ Hl) as [-> _].
      destruct (is_active Σ (life f2)); cbn; auto.
    Qed.

    Lemma resolve_S ks : (forall k, In k ks -> G k = false) ->
      optR (ViewR β) (resolve Σ γ1 ks) (resolve Σ γ2 ks).
    Proof.
      induction ks as [|k ks IH]; intros Hks; cbn; [constructor|].
      pose proof (visible_S k (Hks k (or_introl eq_refl))) as Hv.
      specialize (IH (fun k' Hk' => Hks k' (or_intror Hk'))).
      destruct (visible Σ γ1 k), (visible Σ γ2 k); cbn in Hv; try contradiction; [|exact I].
      destruct (resolve Σ γ1 ks), (resolve Σ γ2 ks); cbn in IH |- *; try contradiction; auto.
      constructor; auto.
    Qed.

    Lemma lookup_view_S k w1 w2 : ViewR β w1 w2 -> optR β (lookup_view K_eq_dec k w1) (lookup_view K_eq_dec k w2).
    Proof.
      induction 1 as [|[k1 p1] [k2 p2] w1 w2 [Hk Hp] _ IH]; cbn in *; [exact I|].
      subst k2; destruct (keqb K_eq_dec k k1); auto.
    Qed.

    Lemma viewr_eq w1 w2 t1 t2 : ViewR β w1 w2 -> ViewR β t1 t2 -> (w1 = t1 <-> w2 = t2).
    Proof.
      intros Hw; revert t1 t2; induction Hw as [|[k1 p1] [k2 p2] w1 w2 [Hk Hp] _ IH];
        intros t1 t2 Ht; destruct Ht as [|[k1' p1'] [k2' p2'] t1 t2 [Hk' Hp'] Ht]; cbn in *;
        try (split; intros; discriminate); [tauto|].
      subst k2 k2'; specialize (IH _ _ Ht).
      split; intros E; injection E as -> -> ->.
      - rewrite (r_fun _ _ _ H _ _ _ Hp Hp'); f_equal; apply IH; reflexivity.
      - rewrite (r_inj _ _ _ H _ _ _ Hp Hp'); f_equal; apply IH; reflexivity.
    Qed.

    Lemma existsb_view_S w1 w2 p1 p2 : ViewR β w1 w2 -> β p1 p2 ->
      existsb (fun kp => Nat.eqb (snd kp) p1) w1 = existsb (fun kp => Nat.eqb (snd kp) p2) w2.
    Proof.
      intros Hw Hp; induction Hw as [|x y w1 w2 [_ Hxy] _ IH]; cbn; [reflexivity|].
      rewrite (beq _ _ _ _ Hxy Hp), IH; reflexivity.
    Qed.

    Lemma resolves_S n m p q : β n m -> β p q -> resolves Σ γ1 n p = resolves Σ γ2 m q.
    Proof.
      intros Hn Hp; unfold resolves; pose proof (r_fib _ _ _ H _ _ Hn) as Hf.
      destruct (fibers γ1 n) as [f1|], (fibers γ2 m) as [f2|]; cbn in Hf; try contradiction; [|reflexivity].
      destruct Hf as (_ & _ & _ & Hl); destruct (life_shape_S _ _ _ Hl) as [_ ->].
      rewrite (existsb_view_S _ _ _ _ (view_of_S _ _ _ Hl) Hp); reflexivity.
    Qed.

    Lemma relied_S n m p q : β n m -> β p q -> relied Σ γ1 n p = relied Σ γ2 m q.
    Proof.
      intros Hn Hp; unfold relied; apply names_S.
      - intros x Ex; unfold resolves; rewrite Ex; apply andb_false_r.
      - intros x Ex; unfold resolves; rewrite Ex; apply andb_false_r.
      - intros x y Hxy; rewrite (beq _ _ _ _ Hxy Hn), (resolves_S _ _ _ _ Hxy Hp); reflexivity.
    Qed.

    (** A pid outside [β] is resolved by nobody. *)
    Lemma viewr_dom1 w1 w2 p : ViewR β w1 w2 ->
      existsb (fun kp => Nat.eqb (snd kp) p) w1 = true -> exists q, β p q.
    Proof.
      induction 1 as [|x y w1 w2 [_ Hxy] _ IH]; cbn; [discriminate|].
      destruct (Nat.eqb_spec (snd x) p) as [<-|_]; cbn; eauto.
    Qed.

    Lemma viewr_dom2 w1 w2 q : ViewR β w1 w2 ->
      existsb (fun kp => Nat.eqb (snd kp) q) w2 = true -> exists p, β p q.
    Proof.
      induction 1 as [|x y w1 w2 [_ Hxy] _ IH]; cbn; [discriminate|].
      destruct (Nat.eqb_spec (snd y) q) as [<-|_]; cbn; eauto.
    Qed.

    Lemma relied_free1 n p : (forall q, ~ β p q) -> relied Σ γ1 n p = false.
    Proof.
      intros Hp; unfold relied; apply Bool.not_true_iff_false; intros E.
      apply existsb_exists in E as (x & _ & Ex); apply andb_prop in Ex as [_ Ex].
      unfold resolves in Ex; destruct (fibers γ1 x) as [f1|] eqn:E1; [|discriminate].
      apply andb_prop in Ex as [_ Ex].
      destruct (r_dom1 _ _ _ H _ _ E1) as [y Hy]; pose proof (r_fib _ _ _ H _ _ Hy) as Hf; rewrite E1 in Hf.
      destruct (fibers γ2 y) as [f2|]; cbn in Hf; [|contradiction].
      destruct Hf as (_ & _ & _ & Hl).
      destruct (viewr_dom1 _ _ _ (view_of_S _ _ _ Hl) Ex) as [q Hq]; exact (Hp q Hq).
    Qed.

    Lemma relied_free2 m q : (forall p, ~ β p q) -> relied Σ γ2 m q = false.
    Proof.
      intros Hq; unfold relied; apply Bool.not_true_iff_false; intros E.
      apply existsb_exists in E as (y & _ & Ey); apply andb_prop in Ey as [_ Ey].
      unfold resolves in Ey; destruct (fibers γ2 y) as [f2|] eqn:E2; [|discriminate].
      apply andb_prop in Ey as [_ Ey].
      destruct (r_dom2 _ _ _ H _ _ E2) as [x Hx]; pose proof (r_fib _ _ _ H _ _ Hx) as Hf; rewrite E2 in Hf.
      destruct (fibers γ1 x) as [f1|]; cbn in Hf; [|contradiction].
      destruct Hf as (_ & _ & _ & Hl).
      destruct (viewr_dom2 _ _ _ (view_of_S _ _ _ Hl) Ey) as [p Hp]; exact (Hq p Hp).
    Qed.

    Lemma held_S n m a1 a2 : β n m -> AccS β a1 a2 -> FreeL β a1 -> FreeR β a2 ->
      held Σ γ1 n a1 = held Σ γ2 m a2.
    Proof.
      intros Hn; unfold held;
        induction 1 as [|u1 u2 a1 a2 Hu _ IH|k p t g a1 a2 _ _ IH|k p t g a1 a2 _ _ IH
                       |k p a1 a2 Hg _ IH|k p a1 a2 Hg _ IH]; intros F1 F2; cbn.
      - reflexivity.
      - rewrite IH by (eapply free_tail1 || eapply free_tail2; eauto).
        destruct u1, u2; cbn in Hu; try contradiction; auto.
        destruct Hu as (-> & Hp & _); rewrite (relied_S _ _ _ _ Hn Hp); reflexivity.
      - apply IH; auto; eapply free_tail1; eauto.
      - apply IH; auto; eapply free_tail2; eauto.
      - rewrite (relied_free1 n p (F1 k p (or_introl eq_refl) Hg)); apply IH; auto; eapply free_tail1; eauto.
      - rewrite (relied_free2 m p (F2 k p (or_introl eq_refl) Hg)); apply IH; auto; eapply free_tail2; eauto.
    Qed.

    Lemma has_child_S n m : β n m -> has_child Σ γ1 n = has_child Σ γ2 m.
    Proof.
      intros Hn; unfold has_child; apply names_S.
      - intros x Ex; rewrite Ex; reflexivity.
      - intros x Ex; rewrite Ex; reflexivity.
      - intros x y Hxy; pose proof (r_fib _ _ _ H _ _ Hxy) as Hf.
        destruct (fibers γ1 x) as [f1|], (fibers γ2 y) as [f2|]; cbn in Hf; try contradiction; [|reflexivity].
        destruct Hf as (_ & Hp & _).
        destruct (parent f1) as [q1|], (parent f2) as [q2|]; cbn in Hp; try contradiction; auto.
        exact (beq _ _ _ _ Hp Hn).
    Qed.

    Context (Hcat : forall c, CompS (prog1 c) (prog2 c)).

    Lemma conflict_S c : conflict K_eq_dec Σ prog1 γ1 c = conflict K_eq_dec Σ prog2 γ2 c.
    Proof.
      unfold conflict; apply names_S.
      - intros x Ex; rewrite Ex; reflexivity.
      - intros x Ex; rewrite Ex; reflexivity.
      - intros x y Hxy; pose proof (r_fib _ _ _ H _ _ Hxy) as Hf.
        destruct (fibers γ1 x) as [f1|], (fibers γ2 y) as [f2|]; cbn in Hf; try contradiction; [|reflexivity].
        destruct Hf as (Hc & _); rewrite Hc.
        destruct (Hcat c) as (_ & Hp1 & _), (Hcat (comp f2)) as (_ & Hp2 & _).
        rewrite Hp1, Hp2; reflexivity.
    Qed.

    Lemma target_S n m : β n m -> optR (ViewR β) (target Σ prog1 γ1 n) (target Σ prog2 γ2 m).
    Proof.
      intros Hn; unfold target; pose proof (r_fib _ _ _ H _ _ Hn) as Hf.
      destruct (fibers γ1 n) as [f1|], (fibers γ2 m) as [f2|]; cbn in Hf; try contradiction; [|exact I].
      destruct Hf as (Hc & _ & Hd & _); rewrite Hc, Hd.
      destruct (disposed f2); [exact I|].
      destruct (Hcat (comp f2)) as (Hdeps & _ & _ & _ & Hg); rewrite Hdeps; apply resolve_S.
      intros k Hk; apply Hg; rewrite Hdeps; exact Hk.
    Qed.

    Lemma target_is_S n m w1 w2 : β n m -> ViewR β w1 w2 ->
      target_is K_eq_dec Σ prog1 γ1 n w1 = target_is K_eq_dec Σ prog2 γ2 m w2.
    Proof.
      intros Hn Hw; unfold target_is; pose proof (target_S _ _ Hn) as Ht.
      destruct (target Σ prog1 γ1 n) as [t1|], (target Σ prog2 γ2 m) as [t2|]; cbn in Ht;
        try contradiction; [|reflexivity].
      pose proof (viewr_eq _ _ _ _ Hw Ht) as E.
      destruct (view_eq_dec K_eq_dec w1 t1), (view_eq_dec K_eq_dec w2 t2); tauto.
    Qed.
  End Derived.

  (** ** State updates keep the relation *)
  Definition ext (β : nat -> nat -> Prop) (a b : nat) : nat -> nat -> Prop :=
    fun x y => β x y \/ (x = a /\ y = b).

  Lemma incl_ext β a b : Incl β (ext β a b).
  Proof. intros x y H; left; exact H. Qed.

  Lemma incl_refl β : Incl β β.
  Proof. intros x y H; exact H. Qed.

  Lemma incl_trans β1 β2 β3 : Incl β1 β2 -> Incl β2 β3 -> Incl β1 β3.
  Proof. intros H1 H2 x y H; auto. Qed.

  Section Updates.
    Context (β : nat -> nat -> Prop) (γ1 γ2 : State) (H : Rel β γ1 γ2).

    Lemma rel_change γ1' γ2' :
      next γ1 <= next γ1' -> next γ2 <= next γ2' ->
      (forall n f, fibers γ1' n = Some f -> exists m, β n m) ->
      (forall m f, fibers γ2' m = Some f -> exists n, β n m) ->
      (forall n m, β n m -> optR (FibS β) (fibers γ1' n) (fibers γ2' m)) ->
      (forall k, BindR β k (binds γ1' k) (binds γ2' k)) ->
      (forall k b, G k = true -> binds γ1' k = Some b -> pid b < next γ1') ->
      (forall k b, G k = true -> binds γ2' k = Some b -> pid b < next γ2') ->
      Rel β γ1' γ2'.
    Proof.
      intros L1 L2 D1 D2 F B G1 G2; split; auto; try apply H.
      intros a b Hab; pose proof (r_lt _ _ _ H _ _ Hab); lia.
    Qed.

    Lemma rel_keep γ1' γ2' :
      next γ1 <= next γ1' -> next γ2 <= next γ2' ->
      (forall k, binds γ1' k = binds γ1 k) -> (forall k, binds γ2' k = binds γ2 k) ->
      (forall n f, fibers γ1' n = Some f -> exists m, β n m) ->
      (forall m f, fibers γ2' m = Some f -> exists n, β n m) ->
      (forall n m, β n m -> optR (FibS β) (fibers γ1' n) (fibers γ2' m)) ->
      Rel β γ1' γ2'.
    Proof.
      intros L1 L2 B1 B2 D1 D2 F; apply rel_change; auto.
      - intros k; rewrite B1, B2; apply H.
      - intros k b Hg Hb; rewrite B1 in Hb; pose proof (r_glt1 _ _ _ H k b Hg Hb); lia.
      - intros k b Hg Hb; rewrite B2 in Hb; pose proof (r_glt2 _ _ _ H k b Hg Hb); lia.
    Qed.

    Lemma fibers_fupd (γ : State) n o x :
      fibers (with_fibers Σ γ (fupd Σ (fibers γ) n o)) x = if Nat.eqb x n then o else fibers γ x.
    Proof. reflexivity. Qed.

    Lemma rel_bump_l : Rel β (bump Σ γ1) γ2.
    Proof. apply rel_keep; cbn; auto; try lia; apply H. Qed.

    Lemma rel_bump_r : Rel β γ1 (bump Σ γ2).
    Proof. apply rel_keep; cbn; auto; try lia; apply H. Qed.

    Lemma rel_log_op_l t a : Rel β (log_op Σ γ1 t a) γ2.
    Proof. apply rel_keep; cbn; auto; try lia; apply H. Qed.

    Lemma rel_log_op_r t a : Rel β γ1 (log_op Σ γ2 t a).
    Proof. apply rel_keep; cbn; auto; try lia; apply H. Qed.

    Lemma rel_log_ini p1 p2 s1 s2 : Rel β (log_ini Σ γ1 p1 s1) (log_ini Σ γ2 p2 s2).
    Proof. apply rel_keep; cbn; auto; try lia; apply H. Qed.

    Lemma rel_log_ini_l p1 s1 : Rel β (log_ini Σ γ1 p1 s1) γ2.
    Proof. apply rel_keep; cbn; auto; try lia; apply H. Qed.

    Lemma rel_log_ini_r p2 s2 : Rel β γ1 (log_ini Σ γ2 p2 s2).
    Proof. apply rel_keep; cbn; auto; try lia; apply H. Qed.

    Lemma rel_set_fiber n m f1 f2 : β n m -> FibS β f1 f2 ->
      Rel β (set_fiber Σ γ1 n f1) (set_fiber Σ γ2 m f2).
    Proof.
      intros Hnm Hf; unfold set_fiber; apply rel_keep; try (cbn; lia); try (intros; reflexivity).
      - intros x g; rewrite fibers_fupd; destruct (Nat.eqb_spec x n) as [->|_]; [eauto | apply H].
      - intros y g; rewrite fibers_fupd; destruct (Nat.eqb_spec y m) as [->|_]; [eauto | apply H].
      - intros x y Hxy; rewrite !fibers_fupd; rewrite (beq _ _ _ H _ _ _ _ Hxy Hnm).
        destruct (Nat.eqb y m); [exact Hf | apply H; exact Hxy].
    Qed.

    Lemma rel_set_fiber_l n m f1 f2 : β n m -> fibers γ2 m = Some f2 -> FibS β f1 f2 ->
      Rel β (set_fiber Σ γ1 n f1) γ2.
    Proof.
      intros Hnm E2 Hf; unfold set_fiber; apply rel_keep; try (cbn; lia); try (intros; reflexivity).
      - intros x g; rewrite fibers_fupd; destruct (Nat.eqb_spec x n) as [->|_]; [eauto | apply H].
      - apply H.
      - intros x y Hxy; rewrite fibers_fupd.
        destruct (Nat.eqb_spec x n) as [->|_]; [|apply H; exact Hxy].
        rewrite <- (r_fun _ _ _ H _ _ _ Hnm Hxy), E2; exact Hf.
    Qed.

    Lemma rel_set_fiber_r n m f1 f2 : β n m -> fibers γ1 n = Some f1 -> FibS β f1 f2 ->
      Rel β γ1 (set_fiber Σ γ2 m f2).
    Proof.
      intros Hnm E1 Hf; unfold set_fiber; apply rel_keep; try (cbn; lia); try (intros; reflexivity).
      - apply H.
      - intros y g; rewrite fibers_fupd; destruct (Nat.eqb_spec y m) as [->|_]; [eauto | apply H].
      - intros x y Hxy; rewrite fibers_fupd.
        destruct (Nat.eqb_spec y m) as [->|_]; [|apply H; exact Hxy].
        rewrite <- (r_inj _ _ _ H _ _ _ Hnm Hxy), E1; exact Hf.
    Qed.

    Lemma rel_remove n m : β n m ->
      Rel β (with_fibers Σ γ1 (fupd Σ (fibers γ1) n None)) (with_fibers Σ γ2 (fupd Σ (fibers γ2) m None)).
    Proof.
      intros Hnm; apply rel_keep; try (cbn; lia); try (intros; reflexivity).
      - intros x g; rewrite fibers_fupd; destruct (Nat.eqb_spec x n); [discriminate | apply H].
      - intros y g; rewrite fibers_fupd; destruct (Nat.eqb_spec y m); [discriminate | apply H].
      - intros x y Hxy; rewrite !fibers_fupd; rewrite (beq _ _ _ H _ _ _ _ Hxy Hnm).
        destruct (Nat.eqb y m); [exact I | apply H; exact Hxy].
    Qed.

    Lemma binds_bupd (γ : State) k o k' :
      binds (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k o)) k' = if keqb K_eq_dec k' k then o else binds γ k'.
    Proof. reflexivity. Qed.

    Lemma keqb_spec k' k : keqb K_eq_dec k' k = true -> k' = k.
    Proof. unfold keqb; destruct (K_eq_dec k' k); congruence. Qed.

    Lemma rel_with_binds k o1 o2 : BindR β k o1 o2 ->
      (G k = true -> forall b, o1 = Some b -> pid b < next γ1) ->
      (G k = true -> forall b, o2 = Some b -> pid b < next γ2) ->
      Rel β (with_binds Σ γ1 (bupd K_eq_dec Σ (binds γ1) k o1)) (with_binds Σ γ2 (bupd K_eq_dec Σ (binds γ2) k o2)).
    Proof.
      intros Ho G1 G2; apply rel_change; try (cbn; lia); try apply H.
      - intros k'; rewrite !binds_bupd; destruct (keqb K_eq_dec k' k) eqn:E; [|apply H].
        apply keqb_spec in E; subst k'; exact Ho.
      - intros k' b Hg Hb; rewrite binds_bupd in Hb; cbn; destruct (keqb K_eq_dec k' k) eqn:E;
          [apply keqb_spec in E; subst k'; eauto | exact (r_glt1 _ _ _ H k' b Hg Hb)].
      - intros k' b Hg Hb; rewrite binds_bupd in Hb; cbn; destruct (keqb K_eq_dec k' k) eqn:E;
          [apply keqb_spec in E; subst k'; eauto | exact (r_glt2 _ _ _ H k' b Hg Hb)].
    Qed.

    Lemma rel_with_binds_l k o1 : BindR β k o1 (binds γ2 k) ->
      (G k = true -> forall b, o1 = Some b -> pid b < next γ1) ->
      Rel β (with_binds Σ γ1 (bupd K_eq_dec Σ (binds γ1) k o1)) γ2.
    Proof.
      intros Ho G1; apply rel_change; try (cbn; lia); try apply H.
      - intros k'; rewrite !binds_bupd; destruct (keqb K_eq_dec k' k) eqn:E; [|apply H].
        apply keqb_spec in E; subst k'; exact Ho.
      - intros k' b Hg Hb; rewrite binds_bupd in Hb; cbn; destruct (keqb K_eq_dec k' k) eqn:E;
          [apply keqb_spec in E; subst k'; eauto | exact (r_glt1 _ _ _ H k' b Hg Hb)].
    Qed.

    Lemma rel_with_binds_r k o2 : BindR β k (binds γ1 k) o2 ->
      (G k = true -> forall b, o2 = Some b -> pid b < next γ2) ->
      Rel β γ1 (with_binds Σ γ2 (bupd K_eq_dec Σ (binds γ2) k o2)).
    Proof.
      intros Ho G2; apply rel_change; try (cbn; lia); try apply H.
      - intros k'; rewrite !binds_bupd; destruct (keqb K_eq_dec k' k) eqn:E; [|apply H].
        apply keqb_spec in E; subst k'; exact Ho.
      - intros k' b Hg Hb; rewrite binds_bupd in Hb; cbn; destruct (keqb K_eq_dec k' k) eqn:E;
          [apply keqb_spec in E; subst k'; eauto | exact (r_glt2 _ _ _ H k' b Hg Hb)].
    Qed.

    (** A binding replaced by one with the same pid, owner, and a state
        still related ([Upd]): on the left, on the right. *)
    Lemma rel_upd_l k b x : binds γ1 k = Some b ->
      (forall s2, R k (bst b) s2 -> R k x s2) ->
      Rel β (with_binds Σ γ1 (bupd K_eq_dec Σ (binds γ1) k (Some (mkBinding Σ (pid b) (owner b) x)))) γ2.
    Proof.
      intros B1 Hx; pose proof (r_bind _ _ _ H k) as Hb; rewrite B1 in Hb.
      apply rel_with_binds_l.
      - unfold BindR in Hb |- *; destruct (G k).
        + destruct Hb as (((s2 & Hs) & Hf) & Hb2); split; [split; [exists s2; cbn; auto | exact Hf] | exact Hb2].
        + destruct (binds γ2 k); cbn in Hb |- *; [|contradiction].
          destruct Hb as (? & ? & ?); repeat split; auto.
      - intros Hg b' [= <-]; cbn; exact (r_glt1 _ _ _ H k b Hg B1).
    Qed.

    Lemma rel_upd_r k b x : binds γ2 k = Some b ->
      (forall s1, R k s1 (bst b) -> R k s1 x) ->
      Rel β γ1 (with_binds Σ γ2 (bupd K_eq_dec Σ (binds γ2) k (Some (mkBinding Σ (pid b) (owner b) x)))).
    Proof.
      intros B2 Hx; pose proof (r_bind _ _ _ H k) as Hb; rewrite B2 in Hb.
      apply rel_with_binds_r.
      - unfold BindR in Hb |- *; destruct (G k).
        + destruct Hb as (Hb1 & ((s1 & Hs) & Hf)); split; [exact Hb1 | split; [exists s1; cbn; auto | exact Hf]].
        + destruct (binds γ1 k); cbn in Hb |- *; [|contradiction].
          destruct Hb as (? & ? & ?); repeat split; auto.
      - intros Hg b' [= <-]; cbn; exact (r_glt2 _ _ _ H k b Hg B2).
    Qed.

    (** A solo binding withdrawn. *)
    Lemma rel_drop_l k : G k = true -> Rel β (with_binds Σ γ1 (bupd K_eq_dec Σ (binds γ1) k None)) γ2.
    Proof.
      intros Hg; apply rel_with_binds_l; [|intros _ b' [=]].
      unfold BindR; rewrite Hg; split; [exact I | exact (proj2 (rel_bind_g _ _ _ k H Hg))].
    Qed.

    Lemma rel_drop_r k : G k = true -> Rel β γ1 (with_binds Σ γ2 (bupd K_eq_dec Σ (binds γ2) k None)).
    Proof.
      intros Hg; apply rel_with_binds_r; [|intros _ b' [=]].
      unfold BindR; rewrite Hg; split; [exact (proj1 (rel_bind_g _ _ _ k H Hg)) | exact I].
    Qed.

    Lemma fresh1 : fibers γ1 (next γ1) = None.
    Proof.
      destruct (fibers γ1 (next γ1)) as [f|] eqn:E; [|reflexivity].
      destruct (r_dom1 _ _ _ H _ _ E) as [m Hm]; pose proof (r_lt _ _ _ H _ _ Hm); lia.
    Qed.

    Lemma fresh2 : fibers γ2 (next γ2) = None.
    Proof.
      destruct (fibers γ2 (next γ2)) as [f|] eqn:E; [|reflexivity].
      destruct (r_dom2 _ _ _ H _ _ E) as [n Hn]; pose proof (r_lt _ _ _ H _ _ Hn); lia.
    Qed.

    (** Both sides draw a name at a corresponding step. *)
    Lemma rel_ext_bump : Rel (ext β (next γ1) (next γ2)) (bump Σ γ1) (bump Σ γ2).
    Proof.
      pose proof (r_lt _ _ _ H) as Hlt; split; cbn.
      - intros a b b' H1 H2; destruct H1 as [H1|[? ?]], H2 as [H2|[? ?]]; subst;
          [exact (r_fun _ _ _ H _ _ _ H1 H2) | pose proof (Hlt _ _ H1); lia | pose proof (Hlt _ _ H2); lia | reflexivity].
      - intros a a' b H1 H2; destruct H1 as [H1|[? ?]], H2 as [H2|[? ?]]; subst;
          [exact (r_inj _ _ _ H _ _ _ H1 H2) | pose proof (Hlt _ _ H1); lia | pose proof (Hlt _ _ H2); lia | reflexivity].
      - intros a b [Hb|[-> ->]]; [pose proof (Hlt _ _ Hb)|]; lia.
      - intros n f E; destruct (r_dom1 _ _ _ H _ _ E) as [m Hm]; exists m; left; exact Hm.
      - intros m f E; destruct (r_dom2 _ _ _ H _ _ E) as [n Hn]; exists n; left; exact Hn.
      - intros n m [Hnm|[-> ->]].
        + eapply optR_mono; [|apply H; exact Hnm]; intros; eapply fibs_mono; [apply incl_ext | eauto].
        + rewrite fresh1, fresh2; exact I.
      - intros k; pose proof (r_bind _ _ _ H k) as Hb; unfold BindR in Hb |- *; destruct (G k) eqn:Hg.
        + destruct Hb as [Hb1 Hb2]; split.
          * destruct (binds γ1 k) as [b|] eqn:B; cbn in Hb1 |- *; [|exact I].
            destruct Hb1 as [Hs Hf]; split; [exact Hs|]; intros q [Hq|[Ep _]]; [exact (Hf q Hq)|].
            pose proof (r_glt1 _ _ _ H k b Hg B); lia.
          * destruct (binds γ2 k) as [b|] eqn:B; cbn in Hb2 |- *; [|exact I].
            destruct Hb2 as [Hs Hf]; split; [exact Hs|]; intros q [Hq|[_ Ep]]; [exact (Hf q Hq)|].
            pose proof (r_glt2 _ _ _ H k b Hg B); lia.
        + eapply optR_mono; [|exact Hb]; intros; eapply binds_mono; [apply incl_ext | eauto].
      - intros k b Hg Hb; pose proof (r_glt1 _ _ _ H k b Hg Hb); lia.
      - intros k b Hg Hb; pose proof (r_glt2 _ _ _ H k b Hg Hb); lia.
    Qed.
  End Updates.

  (** ** Simulating one step *)

  (** The steps one side may take alone: a fiber's skipped operation, or
      the undo of one. *)
  Definition Internal (ℓ : Label) : Prop := exists n, ℓ = LStep n \/ ℓ = LUndo n.

  Definition LabelR (β : nat -> nat -> Prop) (ℓ1 ℓ2 : Label) : Prop :=
    match ℓ1, ℓ2 with
    | OInsert c1, OInsert c2 => c1 = c2
    | ODispose n1, ODispose n2 | OReset n1, OReset n2 | ORestart n1, ORestart n2
    | LBegin n1, LBegin n2 | LStep n1, LStep n2 | LDivert n1, LDivert n2
    | LLeave n1, LLeave n2 | LUndo n1, LUndo n2 | LRetireChild n1, LRetireChild n2
    | LUnloaded n1, LUnloaded n2 | LRemove n1, LRemove n2 => β n1 n2
    | OReact n1 i1, OReact n2 i2 => β n1 n2 /\ i1 = i2
    | _, _ => False
    end.

  Lemma labelr_mono β β' ℓ1 ℓ2 : Incl β β' -> LabelR β ℓ1 ℓ2 -> LabelR β' ℓ1 ℓ2.
  Proof. intros I; destruct ℓ1, ℓ2; cbn; intuition. Qed.

  Local Notation run2 := (run_labels K_eq_dec Σ prog2).
  Local Notation step1 := (step K_eq_dec Σ prog1).
  Local Notation step2 := (step K_eq_dec Σ prog2).
  Local Notation WF1 := (Preservation.WF K_eq_dec Σ prog1).
  Local Notation WF2 := (Preservation.WF K_eq_dec Σ prog2).

  (** A step [ℓ1] of the left side to [γ1'] is matched from [γ2] by some
      internal steps of the right side, then either nothing ([ℓ1] is
      internal itself) or a step under a corresponding label. *)
  (** What an internal step of the right side does, for extensions whose
      rules read more of the state than the core ([Ext/SubstOptional.v]):
      an internal [L-Step] is taken only to match an [L-Step] of the left
      side, at the partner fiber, and leaves every key's visibility and
      every fiber's component in place ([Frame]); an internal [L-Undo] only
      to match an [L-Undo], [L-RetireChild] or [L-Unloaded]. *)
  Definition Frame (γ γ' : State) : Prop :=
    (forall k, visible Σ γ' k = visible Σ γ k) /\
    (forall x f, fibers γ x = Some f -> exists f', fibers γ' x = Some f' /\ comp f' = comp f).

  Definition ISOK (β : nat -> nat -> Prop) (ℓ1 : Label) (γ : State) (ℓ : Label) (γ' : State) : Prop :=
    (exists n x, ℓ1 = LStep n /\ ℓ = LStep x /\ β n x /\ Frame γ γ') \/
    (exists x n, ℓ = LUndo x /\ (ℓ1 = LUndo n \/ ℓ1 = LRetireChild n \/ ℓ1 = LUnloaded n)).

  Inductive IRun (β : nat -> nat -> Prop) (ℓ1 : Label) : State -> list Label -> Prop :=
  | ir_nil γ : IRun β ℓ1 γ []
  | ir_cons γ ℓ γm ls : step2 γ ℓ = Some γm -> ISOK β ℓ1 γ ℓ γm -> IRun β ℓ1 γm ls ->
      IRun β ℓ1 γ (ℓ :: ls).

  Definition Sim (β : nat -> nat -> Prop) (γ1' γ2 : State) (ℓ1 : Label) : Prop :=
    exists β' ls γ2', Incl β β' /\ Forall Internal ls /\ Rel β' γ1' γ2' /\
      ((Internal ℓ1 /\ run2 γ2 ls = Some γ2') \/
       (exists ℓ2, LabelR β' ℓ1 ℓ2 /\ run2 γ2 (ls ++ [ℓ2]) = Some γ2')) /\
      IRun β ℓ1 γ2 ls.

  Lemma sim_cons β γ1' γ2 γ2m ℓ ℓ1 : step2 γ2 ℓ = Some γ2m -> Internal ℓ -> ISOK β ℓ1 γ2 ℓ γ2m ->
    Sim β γ1' γ2m ℓ1 -> Sim β γ1' γ2 ℓ1.
  Proof.
    intros Hs Hi Hok (β' & ls & γ2' & I & Hls & Hr & Hc & Hir); exists β', (ℓ :: ls), γ2'.
    split; [exact I|]; split; [constructor; auto|]; split; [exact Hr|].
    split; [|econstructor; eauto].
    destruct Hc as [[Hi1 Hc]|(ℓ2 & Hl & Hc)]; [left|right; exists ℓ2]; split; auto;
      cbn [run_labels app]; rewrite Hs; exact Hc.
  Qed.

  Lemma sim_now β γ1' γ2 γ2' ℓ1 ℓ2 β' : Incl β β' -> LabelR β' ℓ1 ℓ2 ->
    step2 γ2 ℓ2 = Some γ2' -> Rel β' γ1' γ2' -> Sim β γ1' γ2 ℓ1.
  Proof.
    intros I Hl Hs Hr; exists β', [], γ2'; split; [exact I|]; split; [constructor|]; split; [exact Hr|].
    split; [|constructor].
    right; exists ℓ2; split; auto; cbn [run_labels app]; rewrite Hs; reflexivity.
  Qed.

  Lemma sim_stay β γ1' γ2 ℓ1 : Internal ℓ1 -> Rel β γ1' γ2 -> Sim β γ1' γ2 ℓ1.
  Proof.
    intros Hi Hr; exists β, [], γ2; split; [apply incl_refl|]; split; [constructor|]; split; [exact Hr|].
    split; [left; split; auto | constructor].
  Qed.

  (** A step that rewrites one binding in place, or adds one for the
      stepping fiber, and moves that fiber between lives that are not
      Active, is a [Frame]. *)
  Lemma frame_gen (γ γ' : State) n f l k b' :
    fibers γ n = Some f -> is_active Σ (life f) = false -> is_active Σ l = false ->
    fibers γ' = fupd Σ (fibers γ) n (Some (mkFiber Σ (comp f) (parent f) (disposed f) l)) ->
    binds γ' = bupd K_eq_dec Σ (binds γ) k (Some b') ->
    ((exists b, binds γ k = Some b /\ owner b' = owner b /\ pid b' = pid b) \/
     (binds γ k = None /\ owner b' = n)) ->
    Frame γ γ'.
  Proof.
    intros En Ia Il EF EB Hb; split.
    - intros k'; unfold visible; rewrite EB, EF; unfold bupd, keqb.
      destruct (K_eq_dec k' k) as [->|Hne].
      + destruct Hb as [(b & Bk & Ho & Hp)|(Bk & Ho)]; rewrite Bk; unfold fupd.
        * rewrite Ho, Hp; destruct (Nat.eqb_spec (owner b) n) as [->|]; [|reflexivity].
          rewrite En; cbn; rewrite Il, Ia; reflexivity.
        * rewrite Ho, Nat.eqb_refl; cbn; rewrite Il; reflexivity.
      + destruct (binds γ k') as [b0|]; [|reflexivity]; unfold fupd.
        destruct (Nat.eqb_spec (owner b0) n) as [->|]; [|reflexivity].
        rewrite En; cbn; rewrite Il, Ia; reflexivity.
    - intros x fx Ex; rewrite EF; unfold fupd.
      destruct (Nat.eqb_spec x n) as [->|]; [|exists fx; auto].
      rewrite En in Ex; injection Ex as <-; eexists; split; reflexivity.
  Qed.

  (** ** Traces

      Two label lists correspond when, after dropping internal labels on
      either side, the rest match one for one under [β]. *)
  Inductive TraceR (β : nat -> nat -> Prop) : list Label -> list Label -> Prop :=
  | TR_nil : TraceR β [] []
  | TR_ext ℓ1 ℓ2 tr1 tr2 : LabelR β ℓ1 ℓ2 -> TraceR β tr1 tr2 -> TraceR β (ℓ1 :: tr1) (ℓ2 :: tr2)
  | TR_L ℓ tr1 tr2 : Internal ℓ -> TraceR β tr1 tr2 -> TraceR β (ℓ :: tr1) tr2
  | TR_R ℓ tr1 tr2 : Internal ℓ -> TraceR β tr1 tr2 -> TraceR β tr1 (ℓ :: tr2).

  Lemma trace_internals β ls tr1 tr2 : Forall Internal ls -> TraceR β tr1 tr2 -> TraceR β tr1 (ls ++ tr2).
  Proof. induction 1; intros Ht; cbn; [exact Ht | apply TR_R; auto]. Qed.

  (** ** Helpers *)
  Lemma fibers_set_life (γ : State) n f l :
    fibers (set_life Σ γ n f l) n = Some (mkFiber Σ (comp f) (parent f) (disposed f) l).
  Proof. unfold set_life, set_fiber, fupd; cbn; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma rel_set_life β γ1 γ2 n m f1 f2 l1 l2 : Rel β γ1 γ2 -> β n m -> FibS β f1 f2 ->
    LifeS β (prog1 (comp f1)) l1 l2 -> Rel β (set_life Σ γ1 n f1 l1) (set_life Σ γ2 m f2 l2).
  Proof.
    intros H Hnm (Hc & Hp & Hd & _) Hl; apply rel_set_fiber; auto; repeat split; cbn; auto.
  Qed.

  Lemma rel_set_life_l β γ1 γ2 n m f1 f2 l1 : Rel β γ1 γ2 -> β n m -> fibers γ2 m = Some f2 ->
    FibS β f1 f2 -> LifeS β (prog1 (comp f1)) l1 (life f2) -> Rel β (set_life Σ γ1 n f1 l1) γ2.
  Proof.
    intros H Hnm E (Hc & Hp & Hd & _) Hl; eapply rel_set_fiber_l; eauto; repeat split; cbn; auto.
  Qed.

  Lemma rel_set_life_r β γ1 γ2 n m f1 f2 l2 : Rel β γ1 γ2 -> β n m -> fibers γ1 n = Some f1 ->
    FibS β f1 f2 -> LifeS β (prog1 (comp f1)) (life f1) l2 -> Rel β γ1 (set_life Σ γ2 m f2 l2).
  Proof.
    intros H Hnm E (Hc & Hp & Hd & _) Hl; eapply rel_set_fiber_r; eauto; repeat split; cbn; auto.
  Qed.

  Lemma fibs_of β γ1 γ2 n m f1 f2 : Rel β γ1 γ2 -> β n m ->
    fibers γ1 n = Some f1 -> fibers γ2 m = Some f2 -> FibS β f1 f2.
  Proof. intros H Hnm E1 E2; pose proof (r_fib _ _ _ H _ _ Hnm) as Hf; rewrite E1, E2 in Hf; exact Hf. Qed.

  (** Both sides add a fiber under a fresh name. *)
  Lemma rel_spawn_state β γ1 γ2 c1 c2 : Rel β γ1 γ2 ->
    FibS (ext β (next γ1) (next γ2)) c1 c2 ->
    Rel (ext β (next γ1) (next γ2))
      (bump Σ (with_fibers Σ γ1 (fupd Σ (fibers γ1) (next γ1) (Some c1))))
      (bump Σ (with_fibers Σ γ2 (fupd Σ (fibers γ2) (next γ2) (Some c2)))).
  Proof.
    intros H Hc.
    exact (rel_set_fiber _ _ _ (rel_ext_bump _ _ _ H) (next γ1) (next γ2) c1 c2 (or_intror (conj eq_refl eq_refl)) Hc).
  Qed.

  (** Both sides bind a key under a fresh pid. *)
  Lemma rel_provide_state β γ1 γ2 k n1 n2 s1 s2 : Rel β γ1 γ2 -> β n1 n2 -> G k = false -> R k s1 s2 ->
    binds γ1 k = None -> binds γ2 k = None ->
    Rel (ext β (next γ1) (next γ2))
      (bump Σ (log_ini Σ (with_binds Σ γ1 (bupd K_eq_dec Σ (binds γ1) k (Some (mkBinding Σ (next γ1) n1 s1)))) (next γ1) s1))
      (bump Σ (log_ini Σ (with_binds Σ γ2 (bupd K_eq_dec Σ (binds γ2) k (Some (mkBinding Σ (next γ2) n2 s2)))) (next γ2) s2)).
  Proof.
    intros H Hn Hg Hs E1 E2; pose proof (rel_ext_bump _ _ _ H) as H'.
    apply (rel_change _ _ _ H'); cbn; try lia; try apply H'.
    - intros k'; unfold bupd; destruct (keqb K_eq_dec k' k) eqn:E; [|apply H'].
      apply keqb_spec in E; subst k'; unfold BindR; rewrite Hg; cbn; repeat split; [right; auto | left; exact Hn | exact Hs].
    - intros k' b Hg' Hb; unfold bupd in Hb; destruct (keqb K_eq_dec k' k) eqn:E;
        [apply keqb_spec in E; subst k'; congruence | pose proof (r_glt1 _ _ _ H' k' b Hg' Hb); cbn in *; lia].
    - intros k' b Hg' Hb; unfold bupd in Hb; destruct (keqb K_eq_dec k' k) eqn:E;
        [apply keqb_spec in E; subst k'; congruence | pose proof (r_glt2 _ _ _ H' k' b Hg' Hb); cbn in *; lia].
  Qed.

  (** One side binds a solo key under a fresh pid, outside [β]. *)
  Lemma rel_solo_l β γ1 γ2 k n1 s1 : Rel β γ1 γ2 -> G k = true -> (exists s2, R k s1 s2) ->
    Rel β (bump Σ (log_ini Σ (with_binds Σ γ1 (bupd K_eq_dec Σ (binds γ1) k (Some (mkBinding Σ (next γ1) n1 s1)))) (next γ1) s1)) γ2.
  Proof.
    intros H Hg Hs; apply (rel_change _ _ _ H); cbn; try lia; try apply H.
    - intros k'; unfold bupd; destruct (keqb K_eq_dec k' k) eqn:E; [|apply H].
      apply keqb_spec in E; subst k'; unfold BindR; rewrite Hg; split; [|exact (proj2 (rel_bind_g _ _ _ _ H Hg))].
      cbn; split; [exact Hs|]; intros q Hq; pose proof (r_lt _ _ _ H _ _ Hq); lia.
    - intros k' b Hg' Hb; unfold bupd in Hb; destruct (keqb K_eq_dec k' k) eqn:E;
        [injection Hb as <-; cbn; lia | pose proof (r_glt1 _ _ _ H k' b Hg' Hb); lia].
  Qed.

  Lemma rel_solo_r β γ1 γ2 k n2 s2 : Rel β γ1 γ2 -> G k = true -> (exists s1, R k s1 s2) ->
    Rel β γ1 (bump Σ (log_ini Σ (with_binds Σ γ2 (bupd K_eq_dec Σ (binds γ2) k (Some (mkBinding Σ (next γ2) n2 s2)))) (next γ2) s2)).
  Proof.
    intros H Hg Hs; apply (rel_change _ _ _ H); cbn; try lia; try apply H.
    - intros k'; unfold bupd; destruct (keqb K_eq_dec k' k) eqn:E; [|apply H].
      apply keqb_spec in E; subst k'; unfold BindR; rewrite Hg; split; [exact (proj1 (rel_bind_g _ _ _ _ H Hg))|].
      cbn; split; [exact Hs|]; intros q Hq; pose proof (r_lt _ _ _ H _ _ Hq); lia.
    - intros k' b Hg' Hb; unfold bupd in Hb; destruct (keqb K_eq_dec k' k) eqn:E;
        [injection Hb as <-; cbn; lia | pose proof (r_glt2 _ _ _ H k' b Hg' Hb); lia].
  Qed.

  Lemma kmem_false k ks : ~ In k ks -> kmem K_eq_dec k ks = false.
  Proof.
    intros Hn; destruct (kmem K_eq_dec k ks) eqn:E; [|reflexivity].
    exfalso; apply Hn; apply existsb_exists in E as (k' & Hin & Hk).
    apply keqb_spec in Hk; subst; exact Hin.
  Qed.

  Lemma owned (prog : C -> Component) γ n f k acc P w :
    Preservation.WF K_eq_dec Σ prog γ -> fibers γ n = Some f -> life f = Loading Σ P acc w ->
    HasProv acc k -> exists b, binds γ k = Some b /\ owner b = n.
  Proof.
    intros W E Hl (p & Hin).
    destruct (Preservation.wf_uprov _ _ _ _ W n f k p E) as (b & Hb & _ & Ho); [rewrite Hl; exact Hin|].
    exists b; auto.
  Qed.

  Lemma skip_load (prog : C -> Component) γ n f k a κ acc w b x g o :
    kmem K_eq_dec k (deps (prog (comp f))) = false -> binds γ k = Some b -> owner b = n ->
    run a (next γ) (bst b) = Some (x, g, o) ->
    load_step K_eq_dec Σ prog γ n f (POp k a κ) acc w =
    set_life Σ (bump Σ (log_op Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                 (Some (mkBinding Σ (pid b) (owner b) x)))) (next γ) a)) n f
      (Loading Σ (κ o) (UOp Σ k (pid b) (next γ) g :: acc) w).
  Proof.
    intros Hk Hb Ho Hr; cbn [load_step]; rewrite Hk, Hb, Ho, Nat.eqb_refl, Nat.eqb_refl, Hr; reflexivity.
  Qed.

  Lemma hasprov_cons u a k : HasProv a k -> HasProv (u :: a) k.
  Proof. intros (p & Hp); exists p; right; exact Hp. Qed.

  Lemma hasprov_inv u a k : HasProv (u :: a) k -> (exists p, u = UProv Σ k p) \/ HasProv a k.
  Proof. intros (p & [E|Hin]); [left; exists p; exact E | right; exists p; exact Hin]. Qed.

  Definition NotProv (u : Undo) : Prop := match u with UProv _ _ _ => False | _ => True end.

  Lemma hasprov_np u a k : NotProv u -> HasProv (u :: a) k -> HasProv a k.
  Proof. intros Nu Hp; destruct (hasprov_inv _ _ _ Hp) as [(p & ->)|Ha]; [contradiction | exact Ha]. Qed.

  Lemma hok_l u a1 a2 H1 H2 : NotProv u -> HOK a1 a2 H1 H2 -> HOK (u :: a1) a2 H1 H2.
  Proof.
    intros Nu (P1 & P2 & Q1 & Q2); split; [|split; [exact P2|split; [|exact Q2]]].
    - intros k Hk; apply hasprov_cons, P1, Hk.
    - intros k Hg Hp; apply Q1; [exact Hg | exact (hasprov_np _ _ _ Nu Hp)].
  Qed.

  Lemma hok_r u a1 a2 H1 H2 : NotProv u -> HOK a1 a2 H1 H2 -> HOK a1 (u :: a2) H1 H2.
  Proof.
    intros Nu (P1 & P2 & Q1 & Q2); split; [exact P1|split; [|split; [exact Q1|]]].
    - intros k Hk; apply hasprov_cons, P2, Hk.
    - intros k Hg Hp; apply Q2; [exact Hg | exact (hasprov_np _ _ _ Nu Hp)].
  Qed.

  Lemma hok_provl k p a1 a2 H1 H2 : HOK a1 a2 H1 H2 ->
    HOK (UProv Σ k p :: a1) a2 (fun k' => k' = k \/ H1 k') H2.
  Proof.
    intros (P1 & P2 & Q1 & Q2); split; [|split; [exact P2|split; [|exact Q2]]].
    - intros k' [->|Hk]; [exists p; left; reflexivity | apply hasprov_cons, P1, Hk].
    - intros k' Hg Hp; destruct (hasprov_inv _ _ _ Hp) as [(p' & E)|Ha]; [injection E as -> _; left; reflexivity|].
      right; exact (Q1 k' Hg Ha).
  Qed.

  Lemma hok_provr k p a1 a2 H1 H2 : HOK a1 a2 H1 H2 ->
    HOK a1 (UProv Σ k p :: a2) H1 (fun k' => k' = k \/ H2 k').
  Proof.
    intros (P1 & P2 & Q1 & Q2); split; [exact P1|split; [|split; [exact Q1|]]].
    - intros k' [->|Hk]; [exists p; left; reflexivity | apply hasprov_cons, P2, Hk].
    - intros k' Hg Hp; destruct (hasprov_inv _ _ _ Hp) as [(p' & E)|Ha]; [injection E as -> _; left; reflexivity|].
      right; exact (Q2 k' Hg Ha).
  Qed.

  (** A skipped operation's result does not depend on the other side's
      state: [run] is a function. *)
  Lemma skipl_det k a t s1 s2 : SkipL k a -> R k s1 s2 ->
    exists x g o, run a t s1 = Some (x, g, o) /\ (forall u1 u2, R k u1 u2 -> R k (g u1) u2) /\
      forall s2', R k s1 s2' -> R k x s2'.
  Proof.
    intros Hsk Hs; destruct (Hsk t _ _ Hs) as (x & g & o & Hr & _ & Hg).
    exists x, g, o; split; [exact Hr | split; [exact Hg|]]; intros s2' Hs'.
    destruct (Hsk t _ _ Hs') as (x' & g' & o' & Hr' & Hx' & _); rewrite Hr in Hr'; injection Hr' as -> _ _; exact Hx'.
  Qed.

  Lemma skipr_det k a t s1 s2 : SkipR k a -> R k s1 s2 ->
    exists x g o, run a t s2 = Some (x, g, o) /\ (forall u1 u2, R k u1 u2 -> R k u1 (g u2)) /\
      forall s1', R k s1' s2 -> R k s1' x.
  Proof.
    intros Hsk Hs; destruct (Hsk t _ _ Hs) as (x & g & o & Hr & _ & Hg).
    exists x, g, o; split; [exact Hr | split; [exact Hg|]]; intros s1' Hs'.
    destruct (Hsk t _ _ Hs') as (x' & g' & o' & Hr' & Hx' & _); rewrite Hr in Hr'; injection Hr' as -> _ _; exact Hx'.
  Qed.

  Lemma rel_partner1 β γ1 γ2 k b : Rel β γ1 γ2 -> binds γ1 k = Some b -> exists s2, R k (bst b) s2.
  Proof.
    intros H B; pose proof (r_bind _ _ _ H k) as Hb; rewrite B in Hb; unfold BindR in Hb; destruct (G k).
    - exact (proj1 (proj1 Hb)).
    - destruct (binds γ2 k) as [b2|]; cbn in Hb; [exists (bst b2); apply Hb | contradiction].
  Qed.

  Lemma rel_partner2 β γ1 γ2 k b : Rel β γ1 γ2 -> binds γ2 k = Some b -> exists s1, R k s1 (bst b).
  Proof.
    intros H B; pose proof (r_bind _ _ _ H k) as Hb; rewrite B in Hb; unfold BindR in Hb; destruct (G k).
    - exact (proj1 (proj2 Hb)).
    - destruct (binds γ1 k) as [b1|]; cbn in Hb; [exists (bst b1); apply Hb | contradiction].
  Qed.

  Lemma kmem_true k ks : In k ks -> kmem K_eq_dec k ks = true.
  Proof. intros Hin; apply existsb_exists; exists k; split; [exact Hin | unfold keqb; destruct (K_eq_dec k k); congruence]. Qed.

  Lemma kmem_in k ks : kmem K_eq_dec k ks = true -> In k ks.
  Proof. intros E; apply existsb_exists in E as (k' & Hin & Hk); unfold keqb in Hk; destruct (K_eq_dec k k'); congruence. Qed.

  (** A key the fiber's component provides, and that the fiber holds no
      provide item for, is unbound: only the fiber may provide it. *)
  Lemma unbound (prog : C -> Component) γ n f k P acc w :
    Preservation.WF K_eq_dec Σ prog γ -> fibers γ n = Some f -> life f = Loading Σ P acc w ->
    kmem K_eq_dec k (provs (prog (comp f))) = true -> ~ HasProv acc k -> binds γ k = None.
  Proof.
    intros W E L Hk Hn; destruct (binds γ k) as [b|] eqn:B; [exfalso|reflexivity].
    destruct (Preservation.wf_bind _ _ _ _ W k b B) as (fo & Eo & _ & Hko & Hin).
    destruct (Nat.eq_dec (owner b) n) as [Eq|Ne].
    - rewrite Eq, E in Eo; injection Eo as <-; rewrite L in Hin; apply Hn; exists (pid b); exact Hin.
    - pose proof (Preservation.wf_disjoint _ _ _ _ W _ _ _ _ Ne Eo E) as D.
      unfold Preservation.fprovs in *; unfold overlaps in D.
      assert (X : existsb (fun k0 => kmem K_eq_dec k0 (provs (prog (comp f)))) (provs (prog (comp fo))) = true).
      { apply existsb_exists; exists k; split; [apply kmem_in; exact Hko | exact Hk]. }
      cbn in D, X; rewrite X in D; discriminate.
  Qed.

  (** How an operation of fiber [n] resolves its key: the binding it runs
      on, or [None] when it fails as unresolved. *)
  Definition resolve_op (prog : C -> Component) (γ : State) n (f : Fiber) k (w : View) : option Binding :=
    match (if kmem K_eq_dec k (deps (prog (comp f))) then lookup_view K_eq_dec k w
           else match binds γ k with
                | Some b => if Nat.eqb (owner b) n then Some (pid b) else None
                | None => None
                end), binds γ k with
    | Some p, Some b => if Nat.eqb (pid b) p then Some b else None
    | _, _ => None
    end.

  Lemma resolve_op_binds prog γ n f k w b : resolve_op prog γ n f k w = Some b -> binds γ k = Some b.
  Proof.
    unfold resolve_op; destruct (binds γ k) as [b'|];
      [destruct (if kmem K_eq_dec k (deps (prog (comp f))) then _ else _) as [p|]|
       destruct (if kmem K_eq_dec k (deps (prog (comp f))) then _ else _)]; try discriminate.
    destruct (Nat.eqb (pid b') p); congruence.
  Qed.

  Lemma load_op_eq prog γ n f k a κ acc w :
    load_step K_eq_dec Σ prog γ n f (POp k a κ) acc w =
    match resolve_op prog γ n f k w with
    | Some b =>
        match run a (next γ) (bst b) with
        | Some (s', g, o) =>
            set_life Σ (bump Σ (log_op Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                       (Some (mkBinding Σ (pid b) (owner b) s')))) (next γ) a)) n f
              (Loading Σ (κ o) (UOp Σ k (pid b) (next γ) g :: acc) w)
        | None => set_life Σ (bump Σ γ) n f (Unloading Σ acc w (Some EOp))
        end
    | None => set_life Σ γ n f (Unloading Σ acc w (Some EUnresolved))
    end.
  Proof.
    cbn [load_step]; unfold resolve_op.
    destruct (binds γ k) as [b|];
      destruct (if kmem K_eq_dec k (deps (prog (comp f))) then _ else _) as [p|]; try reflexivity.
    destruct (Nat.eqb_spec (pid b) p) as [<-|]; reflexivity.
  Qed.

  Lemma step_lstep (prog : C -> Component) γ n f P acc w :
    fibers γ n = Some f -> life f = Loading Σ P acc w -> may_step K_eq_dec Σ prog γ n P w = true ->
    step K_eq_dec Σ prog γ (LStep n) = Some (load_step K_eq_dec Σ prog γ n f P acc w).
  Proof. intros E L M; cbn [step]; rewrite E, L, M; reflexivity. Qed.

  Section Steps.
    Context (Hcat : forall c, CompS (prog1 c) (prog2 c)).

    (** *** One matched step of a Loading fiber *)
    Section Load.
      Context (β : nat -> nat -> Prop) (γ1 γ2 : State) (Hr : Rel β γ1 γ2).
      Context (n1 n2 : nat) (Hn : β n1 n2) (f1 f2 : Fiber) (Hf : FibS β f1 f2).
      Context (acc1 acc2 : list Undo) (Ha : AccS β acc1 acc2).
      Context (w1 w2 : View) (Hw : ViewR β w1 w2).

      Local Notation D := (deps (prog1 (comp f1))).
      Local Notation Pr := (provs (prog1 (comp f1))).

      Lemma fail_S z : Rel β (set_life Σ γ1 n1 f1 (Unloading Σ acc1 w1 (Some z)))
                             (set_life Σ γ2 n2 f2 (Unloading Σ acc2 w2 (Some z))).
      Proof. apply rel_set_life; auto; cbn; auto. Qed.

      Lemma load_op_S H1 H2 k a1 a2 κ1 κ2 : G k = false ->
        OpR k a1 a2 -> (forall o1 o2, O k o1 o2 -> ProgS D Pr H1 H2 (κ1 o1) (κ2 o2)) ->
        HOK acc1 acc2 H1 H2 ->
        Rel β (load_step K_eq_dec Σ prog1 γ1 n1 f1 (POp k a1 κ1) acc1 w1)
              (load_step K_eq_dec Σ prog2 γ2 n2 f2 (POp k a2 κ2) acc2 w2).
      Proof.
        intros Hg Hop Hκ HH; pose proof Hf as (Hc & Hp & Hd & _).
        cbn [load_step]; rewrite Hc; destruct (Hcat (comp f2)) as (Hdeps & _); rewrite Hdeps.
        pose proof (rel_bind_ng _ _ _ k Hr Hg) as Hb.
        destruct (binds γ1 k) as [c1|], (binds γ2 k) as [c2|]; cbn in Hb; try contradiction.
        2: { destruct (kmem K_eq_dec k (deps (prog2 (comp f2))));
             [destruct (lookup_view K_eq_dec k w1), (lookup_view K_eq_dec k w2)|]; apply fail_S. }
        destruct Hb as (Hpid & Hown & Hst).
        assert (Hrp : optR β
          (if kmem K_eq_dec k (deps (prog2 (comp f2))) then lookup_view K_eq_dec k w1
           else if Nat.eqb (owner c1) n1 then Some (pid c1) else None)
          (if kmem K_eq_dec k (deps (prog2 (comp f2))) then lookup_view K_eq_dec k w2
           else if Nat.eqb (owner c2) n2 then Some (pid c2) else None)).
        { destruct (kmem K_eq_dec k (deps (prog2 (comp f2)))); [apply lookup_view_S; exact Hw|].
          rewrite (beq _ _ _ Hr _ _ _ _ Hown Hn); destruct (Nat.eqb (owner c2) n2); cbn; auto. }
        destruct (if kmem K_eq_dec k (deps (prog2 (comp f2))) then lookup_view K_eq_dec k w1
                  else if Nat.eqb (owner c1) n1 then Some (pid c1) else None) as [p1|],
                 (if kmem K_eq_dec k (deps (prog2 (comp f2))) then lookup_view K_eq_dec k w2
                  else if Nat.eqb (owner c2) n2 then Some (pid c2) else None) as [p2|];
          cbn in Hrp; try contradiction; [|apply fail_S].
        rewrite (beq _ _ _ Hr _ _ _ _ Hpid Hrp); destruct (Nat.eqb (pid c2) p2); [|apply fail_S].
        pose proof (Hop (next γ1) (next γ2) _ _ Hst) as Ho.
        destruct (run a1 (next γ1) (bst c1)) as [[[x1 g1] o1]|],
                 (run a2 (next γ2) (bst c2)) as [[[x2 g2] o2]|]; try contradiction.
        - destruct Ho as (Hx & Hg' & Hoo).
          apply rel_set_life; auto.
          + apply rel_bump_l, rel_bump_r, rel_log_op_l, rel_log_op_r, rel_with_binds; [exact Hr| |congruence|congruence].
            unfold BindR; rewrite Hg; cbn; repeat split; auto.
          + cbn; split; [exists H1, H2; split; [apply Hκ; exact Hoo|] | split; [constructor; [cbn; auto | exact Ha] | exact Hw]].
            apply hok_l, hok_r; cbn; auto.
        - apply rel_set_life; auto; [apply rel_bump_l, rel_bump_r; exact Hr | cbn; auto].
      Qed.

      Lemma load_provide_S H1 H2 k s1 s2 Q1 Q2 : G k = false ->
        R k s1 s2 -> ProgS D Pr (fun k' => k' = k \/ H1 k') (fun k' => k' = k \/ H2 k') Q1 Q2 ->
        HOK acc1 acc2 H1 H2 ->
        exists β', Incl β β' /\
          Rel β' (load_step K_eq_dec Σ prog1 γ1 n1 f1 (PProvide k s1 Q1) acc1 w1)
                 (load_step K_eq_dec Σ prog2 γ2 n2 f2 (PProvide k s2 Q2) acc2 w2).
      Proof.
        intros Hg Hs HQ HH; pose proof Hf as (Hc & Hp & Hd & _).
        cbn [load_step]; rewrite Hc; destruct (Hcat (comp f2)) as (_ & Hprovs & _); rewrite Hprovs.
        destruct (kmem K_eq_dec k (provs (prog2 (comp f2)))); [|exists β; split; [apply incl_refl | apply fail_S]].
        pose proof (rel_bind_ng _ _ _ k Hr Hg) as Hb.
        destruct (binds γ1 k) as [c1|] eqn:B1, (binds γ2 k) as [c2|] eqn:B2; cbn in Hb; try contradiction;
          [exists β; split; [apply incl_refl | apply fail_S]|].
        exists (ext β (next γ1) (next γ2)); split; [apply incl_ext|].
        apply rel_set_life.
        - exact (rel_provide_state _ _ _ k n1 n2 s1 s2 Hr Hn Hg Hs B1 B2).
        - left; exact Hn.
        - eapply fibs_mono; [apply incl_ext | exact Hf].
        - cbn; split; [|split].
          + exists (fun k' => k' = k \/ H1 k'), (fun k' => k' = k \/ H2 k'); split; [exact HQ|].
            destruct HH as (P1 & P2 & G1 & G2); split; [|split; [|split]].
            * intros k' [->|Hk']; [eexists; left; reflexivity | apply hasprov_cons, P1, Hk'].
            * intros k' [->|Hk']; [eexists; left; reflexivity | apply hasprov_cons, P2, Hk'].
            * intros k' Hg' Hp'; destruct (hasprov_inv _ _ _ Hp') as [(p' & E)|Hp'']; [injection E as -> _; left; reflexivity|].
              right; exact (G1 k' Hg' Hp'').
            * intros k' Hg' Hp'; destruct (hasprov_inv _ _ _ Hp') as [(p' & E)|Hp'']; [injection E as -> _; left; reflexivity|].
              right; exact (G2 k' Hg' Hp'').
          + constructor; [cbn; split; [reflexivity | split; [right; auto | exact Hg]]|].
            eapply accs_mono; [apply incl_ext | exact Ha].
          + eapply viewr_mono; [apply incl_ext | exact Hw].
      Qed.

      Lemma load_spawn_S H1 H2 c Q1 Q2 :
        ProgS D Pr H1 H2 Q1 Q2 -> HOK acc1 acc2 H1 H2 ->
        exists β', Incl β β' /\
          Rel β' (load_step K_eq_dec Σ prog1 γ1 n1 f1 (PSpawn c Q1) acc1 w1)
                 (load_step K_eq_dec Σ prog2 γ2 n2 f2 (PSpawn c Q2) acc2 w2).
      Proof.
        intros HQ HH; pose proof Hf as (Hc & Hp & Hd & _).
        cbn [load_step]; rewrite (conflict_S _ _ _ Hr Hcat c).
        destruct (conflict K_eq_dec Σ prog2 γ2 c); [exists β; split; [apply incl_refl | apply fail_S]|].
        exists (ext β (next γ1) (next γ2)); split; [apply incl_ext|].
        apply rel_set_life.
        - apply rel_spawn_state; [exact Hr|]; cbn; repeat split; auto; left; exact Hn.
        - left; exact Hn.
        - eapply fibs_mono; [apply incl_ext | exact Hf].
        - cbn; split; [|split].
          + exists H1, H2; split; [exact HQ|]; apply hok_l, hok_r; cbn; auto.
          + constructor; [cbn; right; auto|]; eapply accs_mono; [apply incl_ext | exact Ha].
          + eapply viewr_mono; [apply incl_ext | exact Hw].
      Qed.
    End Load.

    Lemma resolve_op_S β γ1 γ2 n1 n2 f1 f2 k w1 w2 : Rel β γ1 γ2 -> β n1 n2 -> FibS β f1 f2 -> ViewR β w1 w2 ->
      G k = false -> optR (BindS β k) (resolve_op prog1 γ1 n1 f1 k w1) (resolve_op prog2 γ2 n2 f2 k w2).
    Proof.
      intros Hr Hn (Hc & _) Hw Hg; unfold resolve_op.
      rewrite Hc; destruct (Hcat (comp f2)) as (Hdeps & _); rewrite Hdeps.
      pose proof (rel_bind_ng _ _ _ k Hr Hg) as Hb.
      destruct (binds γ1 k) as [c1|], (binds γ2 k) as [c2|]; cbn in Hb; try contradiction.
      2: { destruct (kmem K_eq_dec k (deps (prog2 (comp f2))));
           [destruct (lookup_view K_eq_dec k w1), (lookup_view K_eq_dec k w2)|]; exact I. }
      pose proof Hb as (Hpid & Hown & Hst).
      assert (Hrp : optR β
        (if kmem K_eq_dec k (deps (prog2 (comp f2))) then lookup_view K_eq_dec k w1
         else if Nat.eqb (owner c1) n1 then Some (pid c1) else None)
        (if kmem K_eq_dec k (deps (prog2 (comp f2))) then lookup_view K_eq_dec k w2
         else if Nat.eqb (owner c2) n2 then Some (pid c2) else None)).
      { destruct (kmem K_eq_dec k (deps (prog2 (comp f2)))); [apply lookup_view_S; exact Hw|].
        rewrite (beq _ _ _ Hr _ _ _ _ Hown Hn); destruct (Nat.eqb (owner c2) n2); cbn; auto. }
      destruct (if kmem K_eq_dec k (deps (prog2 (comp f2))) then lookup_view K_eq_dec k w1
                else if Nat.eqb (owner c1) n1 then Some (pid c1) else None) as [p1|],
               (if kmem K_eq_dec k (deps (prog2 (comp f2))) then lookup_view K_eq_dec k w2
                else if Nat.eqb (owner c2) n2 then Some (pid c2) else None) as [p2|];
        cbn in Hrp; try contradiction; [|exact I].
      rewrite (beq _ _ _ Hr _ _ _ _ Hpid Hrp); destruct (Nat.eqb (pid c2) p2); cbn; auto.
    Qed.

    (** *** A step of a Loading fiber: induction on [ProgS]. A left skip
        is matched by nothing; a right skip is caught up first. *)
    Lemma lstep_sim D Pr H1 H2 P1 P2 (HPS : ProgS D Pr H1 H2 P1 P2) :
      forall β γ1 γ2 n1 n2 f1 f2 a1 a2 w1 w2,
      WF1 γ1 -> WF2 γ2 -> Rel β γ1 γ2 -> β n1 n2 ->
      fibers γ1 n1 = Some f1 -> fibers γ2 n2 = Some f2 ->
      life f1 = Loading Σ P1 a1 w1 -> life f2 = Loading Σ P2 a2 w2 ->
      D = deps (prog1 (comp f1)) -> Pr = provs (prog1 (comp f1)) -> HOK a1 a2 H1 H2 ->
      may_step K_eq_dec Σ prog1 γ1 n1 P1 w1 = true ->
      Sim β (load_step K_eq_dec Σ prog1 γ1 n1 f1 P1 a1 w1) γ2 (LStep n1).
    Proof.
      induction HPS as [H1 H2|H1 H2|H1 H2 k b1 b2 κ1 κ2 Hg Hop Hκ _|H1 H2 k s1 s2 Q1 Q2 Hg Hs HQ _|H1 H2 c Q1 Q2 HQ _
                       |H1 H2 k a κ P2 Hk Hnd Hsk Hκ IH|H1 H2 k a P1 κ Hk Hnd Hsk Hκ IH
                       |H1 H2 k a κ b2 κ2 Hg Hsk Hκ _|H1 H2 k b1 κ1 a κ Hg Hsk Hκ IH
                       |H1 H2 k s Q1 P2 Hg Hin Hnh Hs HQ IH|H1 H2 k s P1 Q2 Hg Hin Hnh Hs HQ IH];
        intros β γ1 γ2 n1 n2 f1 f2 a1 a2 w1 w2 W1 W2 Hr Hn E1 E2 L1 L2 HD HP HH Hm; subst D Pr;
        pose proof (fibs_of _ _ _ _ _ _ _ Hr Hn E1 E2) as Hf;
        pose proof Hf as (Hc & Hp & Hd & Hl); rewrite L1, L2 in Hl; cbn in Hl;
        destruct Hl as (_ & Ha & Hw).
      - (* PDone *)
        cbn [may_step] in Hm; rewrite (target_is_S _ _ _ Hr Hcat _ _ _ _ Hn Hw) in Hm.
        eapply (sim_now β _ γ2 (load_step K_eq_dec Σ prog2 γ2 n2 f2 PDone a2 w2) _ (LStep n2) β);
          [apply incl_refl | exact Hn | apply step_lstep; auto |].
        cbn [load_step]; apply rel_set_life; auto; cbn; auto.
      - (* PFail *)
        eapply (sim_now β _ γ2 (load_step K_eq_dec Σ prog2 γ2 n2 f2 PFail a2 w2) _ (LStep n2) β);
          [apply incl_refl | exact Hn | apply step_lstep; [exact E2 | exact L2 | reflexivity] |].
        apply fail_S; auto.
      - (* matched operation *)
        eapply (sim_now β _ γ2 (load_step K_eq_dec Σ prog2 γ2 n2 f2 (POp k b2 κ2) a2 w2) _ (LStep n2) β);
          [apply incl_refl | exact Hn | apply step_lstep; [exact E2 | exact L2 | reflexivity] |].
        eapply load_op_S; eauto.
      - (* matched provide *)
        destruct (load_provide_S _ _ _ Hr _ _ Hn _ _ Hf _ _ Ha _ _ Hw H1 H2 k s1 s2 Q1 Q2 Hg Hs HQ HH) as (β' & I & Hr').
        eapply (sim_now β _ γ2 _ _ (LStep n2) β' I); [exact (I _ _ Hn) | apply step_lstep; [exact E2 | exact L2 | reflexivity] | exact Hr'].
      - (* matched spawn *)
        destruct (load_spawn_S _ _ _ Hr _ _ Hn _ _ Hf _ _ Ha _ _ Hw H1 H2 c Q1 Q2 HQ HH) as (β' & I & Hr').
        eapply (sim_now β _ γ2 _ _ (LStep n2) β' I); [exact (I _ _ Hn) | apply step_lstep; [exact E2 | exact L2 | reflexivity] | exact Hr'].
      - (* left skip: the right side stays *)
        destruct HH as (P1h & P2h & G1h & G2h).
        destruct (owned _ _ _ _ _ _ _ _ W1 E1 L1 (P1h k Hk)) as (b & B1 & Ho).
        destruct (rel_partner1 _ _ _ _ _ Hr B1) as [s2 Hs2].
        destruct (skipl_det k a (next γ1) _ _ Hsk Hs2) as (x1 & g1 & o1 & Hrun & Hg & Hx).
        rewrite (skip_load _ _ _ _ k a κ a1 w1 b x1 g1 o1 (kmem_false _ _ Hnd) B1 Ho Hrun).
        apply sim_stay; [exists n1; left; reflexivity|].
        eapply rel_set_life_l; [| exact Hn | exact E2 | exact Hf |].
        { apply rel_bump_l, rel_log_op_l, rel_upd_l; auto. }
        rewrite L2; cbn; split; [|split; [apply AS_skipL; auto | exact Hw]].
        exists H1, H2; split; [apply Hκ|]; apply hok_l; [exact I | split; auto].
      - (* right skip: the right side catches up first *)
        destruct HH as (P1h & P2h & G1h & G2h).
        destruct (owned _ _ _ _ _ _ _ _ W2 E2 L2 (P2h k Hk)) as (b & B2 & Ho).
        destruct (rel_partner2 _ _ _ _ _ Hr B2) as [s1 Hs1].
        destruct (skipr_det k a (next γ2) _ _ Hsk Hs1) as (x2 & g2 & o2 & Hrun & Hg & Hx).
        assert (Hkm : kmem K_eq_dec k (deps (prog2 (comp f2))) = false).
        { rewrite <- Hc; destruct (Hcat (comp f1)) as (Hdeps & _); rewrite <- Hdeps; apply kmem_false, Hnd. }
        pose proof (skip_load _ _ _ _ k a κ a2 w2 b x2 g2 o2 Hkm B2 Ho Hrun) as Hload.
        pose proof (step_lstep prog2 _ _ _ _ _ _ E2 L2 eq_refl) as Hstep; rewrite Hload in Hstep.
        eapply sim_cons; [exact Hstep | exists n2; left; reflexivity | |].
        { left; exists n1, n2; split; [reflexivity|]; split; [reflexivity|]; split; [exact Hn|].
          eapply frame_gen; [exact E2 | rewrite L2; reflexivity | | reflexivity | reflexivity |]; [reflexivity|].
          left; exists b; auto. }
        assert (HH' : HOK a1 (UOp Σ k (pid b) (next γ2) g2 :: a2) H1 H2) by (apply hok_r; [exact I | split; auto]).
        apply (IH o2 β γ1 _ n1 n2 f1 (mkFiber Σ (comp f2) (parent f2) (disposed f2)
                 (Loading Σ (κ o2) (UOp Σ k (pid b) (next γ2) g2 :: a2) w2)) a1 (UOp Σ k (pid b) (next γ2) g2 :: a2) w1 w2 W1).
        + exact (Preservation.preservation _ _ _ _ _ _ W2 Hstep).
        + eapply rel_set_life_r; [| exact Hn | exact E1 | exact Hf |].
          { apply rel_bump_r, rel_log_op_r, rel_upd_r; auto. }
          rewrite L1; cbn; split; [|split; [apply AS_skipR; auto | exact Hw]].
          exists H1, H2; split; [apply Hκ | exact HH'].
        + exact Hn.
        + exact E1.
        + apply fibers_set_life.
        + exact L1.
        + reflexivity.
        + reflexivity.
        + reflexivity.
        + exact HH'.
        + exact Hm.
      - (* left read: fails with the right side's next operation, or stays *)
        rewrite load_op_eq.
        pose proof (resolve_op_S _ _ _ _ _ _ _ k _ _ Hr Hn Hf Hw Hg) as Hro.
        destruct (resolve_op prog1 γ1 n1 f1 k w1) as [c1|] eqn:R1,
                 (resolve_op prog2 γ2 n2 f2 k w2) as [c2|] eqn:R2; cbn in Hro; try contradiction.
        + pose proof Hro as (Hpid & Hown & Hst).
          pose proof (resolve_op_binds _ _ _ _ _ _ _ R1) as B1.
          destruct (skipl_det k a (next γ1) _ _ Hsk Hst) as (x1 & g1 & o1 & Hrun & Hg' & Hx); rewrite Hrun.
          apply sim_stay; [exists n1; left; reflexivity|].
          eapply rel_set_life_l; [| exact Hn | exact E2 | exact Hf |].
          { apply rel_bump_l, rel_log_op_l, rel_upd_l; auto. }
          rewrite L2; cbn; split; [|split; [apply AS_skipL; auto | exact Hw]].
          exists H1, H2; split; [apply Hκ|]; apply hok_l; [exact I | exact HH].
        + eapply (sim_now β _ γ2 (load_step K_eq_dec Σ prog2 γ2 n2 f2 (POp k b2 κ2) a2 w2) _ (LStep n2) β);
            [apply incl_refl | exact Hn | apply step_lstep; [exact E2 | exact L2 | reflexivity] |].
          rewrite load_op_eq, R2; apply fail_S; auto.
      - (* right read: caught up, or fails with the left side's operation *)
        pose proof (resolve_op_S _ _ _ _ _ _ _ k _ _ Hr Hn Hf Hw Hg) as Hro.
        destruct (resolve_op prog1 γ1 n1 f1 k w1) as [c1|] eqn:R1,
                 (resolve_op prog2 γ2 n2 f2 k w2) as [c2|] eqn:R2; cbn in Hro; try contradiction.
        + pose proof Hro as (Hpid & Hown & Hst).
          pose proof (resolve_op_binds _ _ _ _ _ _ _ R2) as B2.
          destruct (skipr_det k a (next γ2) _ _ Hsk Hst) as (x2 & g2 & o2 & Hrun & Hg' & Hx).
          pose proof (step_lstep prog2 _ _ _ _ _ _ E2 L2 eq_refl) as Hstep.
          rewrite load_op_eq, R2, Hrun in Hstep.
          eapply sim_cons; [exact Hstep | exists n2; left; reflexivity | |].
          { left; exists n1, n2; split; [reflexivity|]; split; [reflexivity|]; split; [exact Hn|].
            eapply frame_gen; [exact E2 | rewrite L2; reflexivity | | reflexivity | reflexivity |]; [reflexivity|].
            left; exists c2; auto. }
          assert (HH' : HOK a1 (UOp Σ k (pid c2) (next γ2) g2 :: a2) H1 H2) by (apply hok_r; [exact I | exact HH]).
          apply (IH o2 β γ1 _ n1 n2 f1 (mkFiber Σ (comp f2) (parent f2) (disposed f2)
                   (Loading Σ (κ o2) (UOp Σ k (pid c2) (next γ2) g2 :: a2) w2)) a1 (UOp Σ k (pid c2) (next γ2) g2 :: a2) w1 w2 W1).
          * exact (Preservation.preservation _ _ _ _ _ _ W2 Hstep).
          * eapply rel_set_life_r; [| exact Hn | exact E1 | exact Hf |].
            { apply rel_bump_r, rel_log_op_r, rel_upd_r; auto. }
            rewrite L1; cbn; split; [|split; [apply AS_skipR; auto | exact Hw]].
            exists H1, H2; split; [apply Hκ | exact HH'].
          * exact Hn.
          * exact E1.
          * apply fibers_set_life.
          * exact L1.
          * reflexivity.
          * reflexivity.
          * reflexivity.
          * exact HH'.
          * exact Hm.
        + eapply (sim_now β _ γ2 (load_step K_eq_dec Σ prog2 γ2 n2 f2 (POp k a κ) a2 w2) _ (LStep n2) β);
            [apply incl_refl | exact Hn | apply step_lstep; [exact E2 | exact L2 | reflexivity] |].
          rewrite load_op_eq, R1, load_op_eq, R2; apply fail_S; auto.
      - (* left solo provide: the right side stays *)
        destruct HH as (P1h & P2h & G1h & G2h).
        assert (Hk1 : kmem K_eq_dec k (provs (prog1 (comp f1))) = true) by (apply kmem_true, Hin).
        assert (B1 : binds γ1 k = None).
        { apply (unbound _ _ _ _ _ _ _ _ W1 E1 L1 Hk1); intros Hp1; exact (Hnh (G1h k Hg Hp1)). }
        cbn [load_step]; rewrite Hk1, B1.
        apply sim_stay; [exists n1; left; reflexivity|].
        eapply rel_set_life_l; [| exact Hn | exact E2 | exact Hf |].
        { apply rel_solo_l; auto. }
        rewrite L2; cbn; split; [|split; [apply AS_provL; auto | exact Hw]].
        exists (fun k' => k' = k \/ H1 k'), H2; split; [exact HQ|]; apply hok_provl; split; auto.
      - (* right solo provide: caught up first *)
        destruct HH as (P1h & P2h & G1h & G2h).
        assert (Hk2 : kmem K_eq_dec k (provs (prog2 (comp f2))) = true).
        { rewrite <- Hc; destruct (Hcat (comp f1)) as (_ & Hpv & _); rewrite <- Hpv; apply kmem_true, Hin. }
        assert (B2 : binds γ2 k = None).
        { apply (unbound _ _ _ _ _ _ _ _ W2 E2 L2 Hk2); intros Hp2; exact (Hnh (G2h k Hg Hp2)). }
        pose proof (step_lstep prog2 _ _ _ _ _ _ E2 L2 eq_refl) as Hstep.
        cbn [load_step] in Hstep; rewrite Hk2, B2 in Hstep.
        eapply sim_cons; [exact Hstep | exists n2; left; reflexivity | |].
        { left; exists n1, n2; split; [reflexivity|]; split; [reflexivity|]; split; [exact Hn|].
          eapply frame_gen; [exact E2 | rewrite L2; reflexivity | | reflexivity | reflexivity |]; [reflexivity|].
          right; auto. }
        assert (HH' : HOK a1 (UProv Σ k (next γ2) :: a2) H1 (fun k' => k' = k \/ H2 k')) by (apply hok_provr; split; auto).
        apply (IH β γ1 _ n1 n2 f1 (mkFiber Σ (comp f2) (parent f2) (disposed f2)
                 (Loading Σ Q2 (UProv Σ k (next γ2) :: a2) w2)) a1 (UProv Σ k (next γ2) :: a2) w1 w2 W1).
        + exact (Preservation.preservation _ _ _ _ _ _ W2 Hstep).
        + eapply rel_set_life_r; [| exact Hn | exact E1 | exact Hf |].
          { apply rel_solo_r; auto. }
          rewrite L1; cbn; split; [|split; [apply AS_provR; auto | exact Hw]].
          exists H1, (fun k' => k' = k \/ H2 k'); split; [exact HQ | exact HH'].
        + exact Hn.
        + exact E1.
        + apply fibers_set_life.
        + exact L1.
        + reflexivity.
        + reflexivity.
        + reflexivity.
        + exact HH'.
        + exact Hm.
    Qed.

    (** *** Undo items *)
    Lemma undo_step_S β γ1 γ2 n1 n2 f1 f2 u1 u2 a1 a2 w1 w2 z :
      Rel β γ1 γ2 -> β n1 n2 -> FibS β f1 f2 -> UndoS β u1 u2 -> AccS β a1 a2 -> ViewR β w1 w2 ->
      optR (Rel β) (undo_step K_eq_dec Σ γ1 n1 f1 u1 a1 w1 z) (undo_step K_eq_dec Σ γ2 n2 f2 u2 a2 w2 z).
    Proof.
      intros H Hn Hf Hu Ha Hw.
      assert (Cont : forall γ1' γ2', Rel β γ1' γ2' ->
                Rel β (set_life Σ γ1' n1 f1 (Unloading Σ a1 w1 z)) (set_life Σ γ2' n2 f2 (Unloading Σ a2 w2 z))).
      { intros γ1' γ2' H'; apply rel_set_life; auto; cbn; auto. }
      destruct u1 as [k p t g1|k p|m], u2 as [k' p' t' g2|k' p'|m']; cbn in Hu; try contradiction; cbn [undo_step].
      - destruct Hu as (<- & Hp & Hg & Hng).
        pose proof (rel_bind_ng _ _ _ k H Hng) as Hb.
        destruct (binds γ1 k) as [c1|], (binds γ2 k) as [c2|]; cbn in Hb; try contradiction; [|cbn; apply Cont; exact H].
        destruct Hb as (Hpid & Hown & Hst); rewrite (beq _ _ _ H _ _ _ _ Hpid Hp).
        destruct (Nat.eqb (pid c2) p'); cbn; apply Cont; auto.
        apply rel_with_binds; auto; [|congruence|congruence].
        unfold BindR; rewrite Hng; cbn; repeat split; auto; apply Hg; exact Hst.
      - destruct Hu as (<- & Hp & Hng); rewrite (relied_S _ _ _ H _ _ _ _ Hn Hp).
        destruct (relied Σ γ2 n2 p'); [cbn; auto|].
        pose proof (rel_bind_ng _ _ _ k H Hng) as Hb.
        destruct (binds γ1 k) as [c1|], (binds γ2 k) as [c2|]; cbn in Hb; try contradiction; [|cbn; apply Cont; exact H].
        destruct Hb as (Hpid & _); rewrite (beq _ _ _ H _ _ _ _ Hpid Hp).
        destruct (Nat.eqb (pid c2) p'); cbn; apply Cont; auto.
        apply rel_with_binds; auto; [|congruence|congruence].
        unfold BindR; rewrite Hng; cbn; exact I.
      - pose proof (r_fib _ _ _ H _ _ Hu) as Hm.
        destruct (fibers γ1 m), (fibers γ2 m'); cbn in Hm; try contradiction; cbn; auto.
    Qed.

    (** The left side undoes a skipped operation alone. *)
    Lemma undo_left β γ1 γ2 γ1' n1 n2 f1 f2 k p t g a1 w1 z :
      Rel β γ1 γ2 -> β n1 n2 -> fibers γ2 n2 = Some f2 -> FibS β f1 f2 ->
      (forall u1 u2, R k u1 u2 -> R k (g u1) u2) ->
      LifeS β (prog1 (comp f1)) (Unloading Σ a1 w1 z) (life f2) ->
      undo_step K_eq_dec Σ γ1 n1 f1 (UOp Σ k p t g) a1 w1 z = Some γ1' -> Rel β γ1' γ2.
    Proof.
      intros H Hn E2 Hf Hg Hl; cbn [undo_step].
      destruct (binds γ1 k) as [b|] eqn:B1; [destruct (Nat.eqb (pid b) p)|];
        intros [= <-]; eapply rel_set_life_l; eauto.
      apply rel_upd_l; auto.
    Qed.

    (** The left side withdraws a solo binding alone. *)
    Lemma undo_provl β γ1 γ2 γ1' n1 n2 f1 f2 k p a1 w1 z :
      Rel β γ1 γ2 -> β n1 n2 -> fibers γ2 n2 = Some f2 -> FibS β f1 f2 -> G k = true ->
      LifeS β (prog1 (comp f1)) (Unloading Σ a1 w1 z) (life f2) ->
      undo_step K_eq_dec Σ γ1 n1 f1 (UProv Σ k p) a1 w1 z = Some γ1' -> Rel β γ1' γ2.
    Proof.
      intros H Hn E2 Hf Hg Hl Hs; cbn [undo_step] in Hs.
      destruct (relied Σ γ1 n1 p); [discriminate|].
      destruct (binds γ1 k) as [b|]; [destruct (Nat.eqb (pid b) p)|];
        injection Hs as <-; eapply rel_set_life_l; eauto.
      apply rel_drop_l; auto.
    Qed.

    (** The right side undoes a skipped operation first. *)
    Lemma catch_undo β γ1 γ2 n1 n2 f1 f2 A1 k p t g a2 w1 w2 z :
      Rel β γ1 γ2 -> β n1 n2 -> fibers γ1 n1 = Some f1 -> fibers γ2 n2 = Some f2 ->
      life f1 = Unloading Σ A1 w1 z -> life f2 = Unloading Σ (UOp Σ k p t g :: a2) w2 z ->
      (forall u1 u2, R k u1 u2 -> R k u1 (g u2)) -> AccS β A1 a2 -> FreeL β A1 -> FreeR β a2 ->
      held Σ γ1 n1 A1 = false ->
      exists γ2m, step2 γ2 (LUndo n2) = Some γ2m /\ Rel β γ1 γ2m /\
        fibers γ2m n2 = Some (mkFiber Σ (comp f2) (parent f2) (disposed f2) (Unloading Σ a2 w2 z)).
    Proof.
      intros H Hn E1 E2 L1 L2 Hg Ha F1 F2 Hh.
      pose proof (fibs_of _ _ _ _ _ _ _ H Hn E1 E2) as Hf.
      pose proof Hf as (_ & _ & _ & Hl); rewrite L1, L2 in Hl; cbn in Hl; destruct Hl as (_ & Hw & _).
      assert (Hh2 : held Σ γ2 n2 (UOp Σ k p t g :: a2) = false).
      { unfold held; cbn [existsb]; fold (held Σ γ2 n2 a2).
        rewrite <- (held_S _ _ _ H _ _ _ _ Hn Ha F1 F2); exact Hh. }
      assert (Hrel : forall γ2x, Rel β γ1 γ2x ->
                Rel β γ1 (set_life Σ γ2x n2 f2 (Unloading Σ a2 w2 z))).
      { intros γ2x Hx; eapply rel_set_life_r; eauto; rewrite L1; cbn; auto. }
      cbn [step]; rewrite E2, L2, Hh2; cbn [undo_step].
      destruct (binds γ2 k) as [b|] eqn:B2; [destruct (Nat.eqb (pid b) p)|];
        (eexists; split; [reflexivity | split; [apply Hrel | apply fibers_set_life]]); auto.
      apply rel_upd_r; auto.
    Qed.

    (** The right side withdraws a solo binding first. *)
    Lemma catch_prov β γ1 γ2 n1 n2 f1 f2 A1 k p a2 w1 w2 z :
      Rel β γ1 γ2 -> β n1 n2 -> fibers γ1 n1 = Some f1 -> fibers γ2 n2 = Some f2 ->
      life f1 = Unloading Σ A1 w1 z -> life f2 = Unloading Σ (UProv Σ k p :: a2) w2 z ->
      G k = true -> AccS β A1 a2 -> FreeL β A1 -> FreeR β (UProv Σ k p :: a2) ->
      held Σ γ1 n1 A1 = false ->
      exists γ2m, step2 γ2 (LUndo n2) = Some γ2m /\ Rel β γ1 γ2m /\
        fibers γ2m n2 = Some (mkFiber Σ (comp f2) (parent f2) (disposed f2) (Unloading Σ a2 w2 z)).
    Proof.
      intros H Hn E1 E2 L1 L2 Hg Ha F1 F2 Hh.
      pose proof (fibs_of _ _ _ _ _ _ _ H Hn E1 E2) as Hf.
      pose proof Hf as (_ & _ & _ & Hl); rewrite L1, L2 in Hl; cbn in Hl; destruct Hl as (_ & Hw & _).
      pose proof (relied_free2 _ _ _ H n2 p (F2 k p (or_introl eq_refl) Hg)) as Hrl.
      assert (Hh2 : held Σ γ2 n2 (UProv Σ k p :: a2) = false).
      { unfold held; cbn [existsb]; fold (held Σ γ2 n2 a2); rewrite Hrl; cbn.
        rewrite <- (held_S _ _ _ H _ _ _ _ Hn Ha F1 (free_tail2 _ _ _ F2)); exact Hh. }
      assert (Hrel : forall γ2x, Rel β γ1 γ2x ->
                Rel β γ1 (set_life Σ γ2x n2 f2 (Unloading Σ a2 w2 z))).
      { intros γ2x Hx; eapply rel_set_life_r; eauto; rewrite L1; cbn; auto. }
      cbn [step]; rewrite E2, L2, Hh2; cbn [undo_step]; rewrite Hrl.
      destruct (binds γ2 k) as [b|] eqn:B2; [destruct (Nat.eqb (pid b) p)|];
        (eexists; split; [reflexivity | split; [apply Hrel | apply fibers_set_life]]); auto.
      apply rel_drop_r; auto.
    Qed.

    Lemma undo_sim β A1 A2 (HA : AccS β A1 A2) :
      forall γ1 γ2 n1 n2 f1 f2 w1 w2 z u1 a1 γ1',
      Rel β γ1 γ2 -> β n1 n2 -> fibers γ1 n1 = Some f1 -> fibers γ2 n2 = Some f2 ->
      life f1 = Unloading Σ A1 w1 z -> life f2 = Unloading Σ A2 w2 z -> A1 = u1 :: a1 ->
      FreeL β A1 -> FreeR β A2 ->
      held Σ γ1 n1 A1 = false -> undo_step K_eq_dec Σ γ1 n1 f1 u1 a1 w1 z = Some γ1' ->
      Sim β γ1' γ2 (LUndo n1).
    Proof.
      induction HA as [|u1' u2 a1' a2 Hu Ha _|k p t g a1' a2 Hg Ha _|k p t g a1' a2 Hg Ha IH
                      |k p a1' a2 Hg Ha _|k p a1' a2 Hg Ha IH];
        intros γ1 γ2 n1 n2 f1 f2 w1 w2 z u1 a1 γ1' H Hn E1 E2 L1 L2 EA F1 F2 Hh Hs; try discriminate.
      - injection EA as <- <-.
        pose proof (fibs_of _ _ _ _ _ _ _ H Hn E1 E2) as Hf.
        pose proof Hf as (_ & _ & _ & Hl); rewrite L1, L2 in Hl; cbn in Hl; destruct Hl as (_ & Hw & _).
        pose proof (undo_step_S β γ1 γ2 n1 n2 f1 f2 u1' u2 a1' a2 w1 w2 z H Hn Hf Hu Ha Hw) as Hr; rewrite Hs in Hr.
        destruct (undo_step K_eq_dec Σ γ2 n2 f2 u2 a2 w2 z) as [γ2'|] eqn:Hs2; cbn in Hr; [|contradiction].
        eapply (sim_now β _ γ2 γ2' _ (LUndo n2) β); [apply incl_refl | exact Hn | | exact Hr].
        cbn [step]; rewrite E2, L2.
        rewrite <- (held_S _ _ _ H _ _ _ _ Hn (AS_cons _ _ _ _ _ Hu Ha) F1 F2), Hh; exact Hs2.
      - injection EA as <- <-.
        apply sim_stay; [exists n1; right; reflexivity|].
        pose proof (fibs_of _ _ _ _ _ _ _ H Hn E1 E2) as Hf.
        pose proof Hf as (_ & _ & _ & Hl); rewrite L1, L2 in Hl; cbn in Hl; destruct Hl as (_ & Hw & _).
        eapply undo_left; eauto; rewrite L2; cbn; auto.
      - destruct (catch_undo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z H Hn E1 E2 L1 L2 Hg Ha F1 (free_tail2 _ _ _ F2) Hh)
          as (γ2m & Hst & Hm & Em).
        eapply sim_cons; [exact Hst | exists n2; right; reflexivity | right; exists n2, n1; split; [reflexivity | auto] |].
        eapply IH; eauto; [reflexivity | eapply free_tail2; eauto].
      - injection EA as <- <-.
        apply sim_stay; [exists n1; right; reflexivity|].
        pose proof (fibs_of _ _ _ _ _ _ _ H Hn E1 E2) as Hf.
        pose proof Hf as (_ & _ & _ & Hl); rewrite L1, L2 in Hl; cbn in Hl; destruct Hl as (_ & Hw & _).
        eapply undo_provl; eauto; rewrite L2; cbn; auto.
      - destruct (catch_prov _ _ _ _ _ _ _ _ _ _ _ _ _ z H Hn E1 E2 L1 L2 Hg Ha F1 F2 Hh)
          as (γ2m & Hst & Hm & Em).
        eapply sim_cons; [exact Hst | exists n2; right; reflexivity | right; exists n2, n1; split; [reflexivity | auto] |].
        eapply IH; eauto; [reflexivity | eapply free_tail2; eauto].
    Qed.

    Lemma retire_sim β A1 A2 (HA : AccS β A1 A2) :
      forall γ1 γ2 n1 n2 f1 f2 w1 w2 z m1 a1 g1,
      Rel β γ1 γ2 -> β n1 n2 -> fibers γ1 n1 = Some f1 -> fibers γ2 n2 = Some f2 ->
      life f1 = Unloading Σ A1 w1 z -> life f2 = Unloading Σ A2 w2 z -> A1 = USpawn Σ m1 :: a1 ->
      FreeL β A1 -> FreeR β A2 ->
      fibers γ1 m1 = Some g1 -> held Σ γ1 n1 A1 = false -> disposed g1 = false ->
      Sim β (set_fiber Σ γ1 m1 (mkFiber Σ (comp g1) (parent g1) true (life g1))) γ2 (LRetireChild n1).
    Proof.
      induction HA as [|u1' u2 a1' a2 Hu Ha _|k p t g a1' a2 Hg Ha _|k p t g a1' a2 Hg Ha IH
                      |k p a1' a2 Hg Ha _|k p a1' a2 Hg Ha IH];
        intros γ1 γ2 n1 n2 f1 f2 w1 w2 z m1 a1 g1 H Hn E1 E2 L1 L2 EA F1 F2 Eg Hh Hd; try discriminate.
      - injection EA as -> ->.
        destruct u2 as [| |m2]; cbn in Hu; try contradiction.
        pose proof (r_fib _ _ _ H _ _ Hu) as Hm; rewrite Eg in Hm.
        destruct (fibers γ2 m2) as [g2|] eqn:Eg2; cbn in Hm; [|contradiction].
        pose proof Hm as (Hc & Hp & Hdg & Hl).
        eapply (sim_now β _ γ2 _ _ (LRetireChild n2) β); [apply incl_refl | exact Hn | | ].
        + cbn [step]; rewrite E2, L2, Eg2.
          rewrite <- (held_S _ _ _ H _ _ _ _ Hn (AS_cons _ (USpawn Σ m1) (USpawn Σ m2) _ _ Hu Ha) F1 F2), Hh, <- Hdg, Hd; reflexivity.
        + apply rel_set_fiber; auto; repeat split; cbn; auto.
      - destruct (catch_undo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z H Hn E1 E2 L1 L2 Hg Ha F1 (free_tail2 _ _ _ F2) Hh)
          as (γ2m & Hst & Hm & Em).
        eapply sim_cons; [exact Hst | exists n2; right; reflexivity | right; exists n2, n1; split; [reflexivity | auto] |].
        eapply IH; eauto; [reflexivity | eapply free_tail2; eauto].
      - destruct (catch_prov _ _ _ _ _ _ _ _ _ _ _ _ _ z H Hn E1 E2 L1 L2 Hg Ha F1 F2 Hh)
          as (γ2m & Hst & Hm & Em).
        eapply sim_cons; [exact Hst | exists n2; right; reflexivity | right; exists n2, n1; split; [reflexivity | auto] |].
        eapply IH; eauto; [reflexivity | eapply free_tail2; eauto].
    Qed.

    Lemma unloaded_sim β A1 A2 (HA : AccS β A1 A2) :
      forall γ1 γ2 n1 n2 f1 f2 w1 w2 z,
      Rel β γ1 γ2 -> β n1 n2 -> fibers γ1 n1 = Some f1 -> fibers γ2 n2 = Some f2 ->
      life f1 = Unloading Σ A1 w1 z -> life f2 = Unloading Σ A2 w2 z -> A1 = [] -> FreeR β A2 ->
      Sim β (set_life Σ γ1 n1 f1 (Inactive Σ z)) γ2 (LUnloaded n1).
    Proof.
      induction HA as [|u1' u2 a1' a2 Hu Ha _|k p t g a1' a2 Hg Ha _|k p t g a1' a2 Hg Ha IH
                      |k p a1' a2 Hg Ha _|k p a1' a2 Hg Ha IH];
        intros γ1 γ2 n1 n2 f1 f2 w1 w2 z H Hn E1 E2 L1 L2 EA F2; try discriminate.
      - pose proof (fibs_of _ _ _ _ _ _ _ H Hn E1 E2) as Hf.
        eapply (sim_now β _ γ2 _ _ (LUnloaded n2) β); [apply incl_refl | exact Hn | | ].
        + cbn [step]; rewrite E2, L2; reflexivity.
        + apply rel_set_life; auto; cbn; auto.
      - subst a1'; destruct (catch_undo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z H Hn E1 E2 L1 L2 Hg Ha
                               (fun _ _ Hin => match Hin with end) (free_tail2 _ _ _ F2) eq_refl)
          as (γ2m & Hst & Hm & Em).
        eapply sim_cons; [exact Hst | exists n2; right; reflexivity | right; exists n2, n1; split; [reflexivity | auto] |].
        eapply IH; eauto; [reflexivity | eapply free_tail2; eauto].
      - subst a1'; destruct (catch_prov _ _ _ _ _ _ _ _ _ _ _ _ _ z H Hn E1 E2 L1 L2 Hg Ha
                               (fun _ _ Hin => match Hin with end) F2 eq_refl)
          as (γ2m & Hst & Hm & Em).
        eapply sim_cons; [exact Hst | exists n2; right; reflexivity | right; exists n2, n1; split; [reflexivity | auto] |].
        eapply IH; eauto; [reflexivity | eapply free_tail2; eauto].
    Qed.

    (** Provide items of solo keys carry pids outside [β], by [WF]. *)
    Lemma free_of1 β γ1 γ2 n f : WF1 γ1 -> Rel β γ1 γ2 -> fibers γ1 n = Some f -> FreeL β (acc_of Σ (life f)).
    Proof.
      intros W H E k p Hin Hg q Hq.
      destruct (Preservation.wf_uprov _ _ _ _ W n f k p E Hin) as (b & B & Ep & _).
      pose proof (proj1 (rel_bind_g _ _ _ k H Hg)) as Hb; rewrite B in Hb.
      apply (proj2 Hb q); rewrite Ep; exact Hq.
    Qed.

    Lemma free_of2 β γ1 γ2 m f : WF2 γ2 -> Rel β γ1 γ2 -> fibers γ2 m = Some f -> FreeR β (acc_of Σ (life f)).
    Proof.
      intros W H E k p Hin Hg q Hq.
      destruct (Preservation.wf_uprov _ _ _ _ W m f k p E Hin) as (b & B & Ep & _).
      pose proof (proj2 (rel_bind_g _ _ _ k H Hg)) as Hb; rewrite B in Hb.
      apply (proj2 Hb q); rewrite Ep; exact Hq.
    Qed.

    Lemma pair_of β γ1 γ2 n f1 : Rel β γ1 γ2 -> fibers γ1 n = Some f1 ->
      exists m f2, β n m /\ fibers γ2 m = Some f2 /\ FibS β f1 f2.
    Proof.
      intros H E1; destruct (r_dom1 _ _ _ H _ _ E1) as [m Hm].
      pose proof (r_fib _ _ _ H _ _ Hm) as Hf; rewrite E1 in Hf.
      destruct (fibers γ2 m) as [f2|] eqn:E2; cbn in Hf; [|contradiction].
      exists m, f2; split; [exact Hm | split; [exact E2 | exact Hf]].
    Qed.

    (** *** One step, every label *)
    Theorem step_sim β γ1 γ2 ℓ1 γ1' : WF1 γ1 -> WF2 γ2 -> Rel β γ1 γ2 ->
      step1 γ1 ℓ1 = Some γ1' -> Sim β γ1' γ2 ℓ1.
    Proof.
      intros W1 W2 H Hs.
      destruct ℓ1 as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [step] in Hs.
      1: { (* OInsert *)
        rewrite (conflict_S _ _ _ H Hcat c) in Hs.
        destruct (conflict K_eq_dec Σ prog2 γ2 c) eqn:Hc2; [discriminate|]; injection Hs as <-.
        eapply (sim_now β _ γ2 _ _ (OInsert c) (ext β (next γ1) (next γ2))); [apply incl_ext | reflexivity | |].
        - cbn [step]; rewrite Hc2; reflexivity.
        - apply rel_spawn_state; [exact H|]; cbn; repeat split; auto. }
      all: destruct (fibers γ1 n) as [f1|] eqn:E1; [|discriminate].
      all: destruct (pair_of _ _ _ _ _ H E1) as (m & f2 & Hm & E2 & Hf).
      all: pose proof Hf as (Hc & Hp & Hd & Hl).
      - (* ODispose *)
        injection Hs as <-.
        eapply (sim_now β _ γ2 _ _ (ODispose m) β); [apply incl_refl | exact Hm | cbn [step]; rewrite E2; reflexivity |].
        apply rel_set_fiber; auto; repeat split; cbn; auto.
      - (* OReset *)
        destruct (life f1) as [[z|]|P a w|a w|a w z] eqn:L1; try discriminate; injection Hs as <-.
        destruct (life f2) as [[z'|]|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction; try discriminate.
        eapply (sim_now β _ γ2 _ _ (OReset m) β); [apply incl_refl | exact Hm | cbn [step]; rewrite E2, L2; reflexivity |].
        apply rel_set_life; auto; cbn; auto.
      - (* LBegin *)
        destruct (life f1) as [[z|]|P a w|a w|a w z] eqn:L1; try discriminate.
        pose proof (target_S _ _ _ H Hcat _ _ Hm) as Ht.
        destruct (target Σ prog1 γ1 n) as [w1|]; [|discriminate]; injection Hs as <-.
        destruct (target Σ prog2 γ2 m) as [w2|] eqn:T2; cbn in Ht; [|contradiction].
        destruct (life f2) as [[z'|]|P2 a2 w2'|a2 w2'|a2 w2' z2] eqn:L2; cbn in Hl; try contradiction; try discriminate.
        eapply (sim_now β _ γ2 _ _ (LBegin m) β); [apply incl_refl | exact Hm | cbn [step]; rewrite E2, L2, T2; reflexivity |].
        apply rel_set_life; auto; cbn; split; [|split; [constructor | exact Ht]].
        exists (fun _ => False), (fun _ => False); split.
        + rewrite Hc; destruct (Hcat (comp f2)) as (_ & _ & _ & Hb & _); exact Hb.
        + split; [intros _ []|split; [intros _ []|split; intros k _ (p & [])]].
      - (* LStep *)
        destruct (life f1) as [z|P a w|a w|a w z] eqn:L1; try discriminate.
        destruct (may_step K_eq_dec Σ prog1 γ1 n P w) eqn:Hmay; [|discriminate]; injection Hs as <-.
        destruct (life f2) as [z'|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction.
        destruct Hl as ((H1 & H2 & HPS & HH) & _ & _).
        exact (lstep_sim _ _ _ _ _ _ HPS β γ1 γ2 n m f1 f2 a a2 w w2 W1 W2 H Hm E1 E2 L1 L2 eq_refl eq_refl HH Hmay).
      - (* LDivert *)
        destruct (life f1) as [z|P a w|a w|a w z] eqn:L1; try discriminate.
        destruct (life f2) as [z'|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction.
        destruct Hl as (_ & Ha & Hw).
        rewrite (target_is_S _ _ _ H Hcat _ _ _ _ Hm Hw) in Hs.
        destruct (target_is K_eq_dec Σ prog2 γ2 m w2) eqn:Ti; [discriminate|]; injection Hs as <-.
        eapply (sim_now β _ γ2 _ _ (LDivert m) β); [apply incl_refl | exact Hm | cbn [step]; rewrite E2, L2, Ti; reflexivity |].
        apply rel_set_life; auto; cbn; auto.
      - (* LLeave *)
        destruct (life f1) as [z|P a w|a w|a w z] eqn:L1; try discriminate.
        destruct (life f2) as [z'|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction.
        destruct Hl as (Ha & Hw).
        rewrite (target_is_S _ _ _ H Hcat _ _ _ _ Hm Hw) in Hs.
        destruct (target_is K_eq_dec Σ prog2 γ2 m w2) eqn:Ti; [discriminate|]; injection Hs as <-.
        eapply (sim_now β _ γ2 _ _ (LLeave m) β); [apply incl_refl | exact Hm | cbn [step]; rewrite E2, L2, Ti; reflexivity |].
        apply rel_set_life; auto; cbn; auto.
      - (* LUndo *)
        destruct (life f1) as [z|P a w|a w|[|u a] w z] eqn:L1; try discriminate.
        destruct (held Σ γ1 n (u :: a)) eqn:Hh; [discriminate|].
        destruct (life f2) as [z'|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction.
        destruct Hl as (Ha & Hw & <-).
        pose proof (free_of1 _ _ _ _ _ W1 H E1) as F1; pose proof (free_of2 _ _ _ _ _ W2 H E2) as F2.
        rewrite L1 in F1; rewrite L2 in F2.
        exact (undo_sim _ _ _ Ha γ1 γ2 n m f1 f2 w w2 z u a γ1' H Hm E1 E2 L1 L2 eq_refl F1 F2 Hh Hs).
      - (* LRetireChild *)
        destruct (life f1) as [z|P a w|a w|[|[| |m1] a] w z] eqn:L1; try discriminate.
        destruct (fibers γ1 m1) as [g1|] eqn:Eg; [|discriminate].
        destruct (held Σ γ1 n (USpawn Σ m1 :: a) || disposed g1) eqn:Hhd; [discriminate|]; injection Hs as <-.
        apply orb_false_iff in Hhd as [Hh Hdg].
        destruct (life f2) as [z'|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction.
        destruct Hl as (Ha & Hw & <-).
        pose proof (free_of1 _ _ _ _ _ W1 H E1) as F1; pose proof (free_of2 _ _ _ _ _ W2 H E2) as F2.
        rewrite L1 in F1; rewrite L2 in F2.
        exact (retire_sim _ _ _ Ha γ1 γ2 n m f1 f2 w w2 z m1 a g1 H Hm E1 E2 L1 L2 eq_refl F1 F2 Eg Hh Hdg).
      - (* LUnloaded *)
        destruct (life f1) as [z|P a w|a w|[|u a] w z] eqn:L1; try discriminate; injection Hs as <-.
        destruct (life f2) as [z'|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction.
        destruct Hl as (Ha & Hw & <-).
        pose proof (free_of2 _ _ _ _ _ W2 H E2) as F2; rewrite L2 in F2.
        exact (unloaded_sim _ _ _ Ha γ1 γ2 n m f1 f2 w w2 z H Hm E1 E2 L1 L2 eq_refl F2).
      - (* LRemove *)
        destruct (life f1) as [z|P a w|a w|a w z] eqn:L1; try discriminate.
        destruct (life f2) as [z'|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction.
        rewrite Hd, (has_child_S _ _ _ H _ _ Hm) in Hs.
        destruct (disposed f2 && negb (has_child Σ γ2 m)) eqn:Hr; [|discriminate]; injection Hs as <-.
        eapply (sim_now β _ γ2 _ _ (LRemove m) β); [apply incl_refl | exact Hm | cbn [step]; rewrite E2, L2, Hr; reflexivity |].
        apply rel_remove; auto.
      - (* OReact *)
        destruct (life f1) as [z|P a w|a w|a w z] eqn:L1; try discriminate.
        destruct (life f2) as [z'|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction.
        destruct Hl as (Ha & Hw).
        rewrite Hc in Hs; destruct (Hcat (comp f2)) as (_ & _ & Hreacts & _); rewrite Hreacts in Hs.
        destruct (nth_error (reacts (prog2 (comp f2))) i) as [c|] eqn:Ei; [|discriminate].
        rewrite Hd, (conflict_S _ _ _ H Hcat c) in Hs.
        destruct (disposed f2 || conflict K_eq_dec Σ prog2 γ2 c) eqn:Hdc; [discriminate|]; injection Hs as <-.
        eapply (sim_now β _ γ2 _ _ (OReact m i) (ext β (next γ1) (next γ2))); [apply incl_ext | split; [left; exact Hm | reflexivity] | |].
        + cbn [step]; rewrite E2, L2, Ei, Hdc; reflexivity.
        + apply rel_set_life.
          * apply rel_spawn_state; [exact H|]; cbn; repeat split; auto; left; exact Hm.
          * left; exact Hm.
          * eapply fibs_mono; [apply incl_ext | exact Hf].
          * cbn; split; [constructor; [cbn; right; auto | eapply accs_mono; [apply incl_ext | exact Ha]]|].
            eapply viewr_mono; [apply incl_ext | exact Hw].
      - (* ORestart *)
        rewrite Hd in Hs; destruct (disposed f2) eqn:Hd2; [discriminate|].
        destruct (life f1) as [z|P a w|a w|a w z] eqn:L1; try discriminate; injection Hs as <-;
          destruct (life f2) as [z'|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction.
        + destruct Hl as (_ & Ha & Hw).
          eapply (sim_now β _ γ2 _ _ (ORestart m) β); [apply incl_refl | exact Hm | cbn [step]; rewrite E2, Hd2, L2; reflexivity |].
          apply rel_set_life; auto; cbn; auto.
        + destruct Hl as (Ha & Hw).
          eapply (sim_now β _ γ2 _ _ (ORestart m) β); [apply incl_refl | exact Hm | cbn [step]; rewrite E2, Hd2, L2; reflexivity |].
          apply rel_set_life; auto; cbn; auto.
    Qed.

    (** An insertion is matched by the same insertion at once, the two
        new names related. *)
    Lemma insert_sim β γ1 γ2 c γ1' : Rel β γ1 γ2 -> step1 γ1 (OInsert c) = Some γ1' ->
      exists γ2', step2 γ2 (OInsert c) = Some γ2' /\ Rel (ext β (next γ1) (next γ2)) γ1' γ2'.
    Proof.
      intros H Hs; cbn [step] in Hs.
      rewrite (conflict_S _ _ _ H Hcat c) in Hs.
      destruct (conflict K_eq_dec Σ prog2 γ2 c) eqn:Hc2; [discriminate|]; injection Hs as <-.
      eexists; split; [cbn [step]; rewrite Hc2; reflexivity|].
      apply rel_spawn_state; [exact H|]; cbn; repeat split; auto.
    Qed.

    (** [L-Unloaded], recording the view the right side unloads from: the
        right fiber first undoes its skipped items, keeping its view. *)
    Definition SimU (β : nat -> nat -> Prop) (γ1' γ2 : State) (n2 : nat) (w2 : View) : Prop :=
      exists ls γ2a γ2' f2a z, Forall Internal ls /\ run2 γ2 ls = Some γ2a /\
        fibers γ2a n2 = Some f2a /\ life f2a = Unloading Σ [] w2 z /\
        step2 γ2a (LUnloaded n2) = Some γ2' /\ Rel β γ1' γ2' /\ Forall (fun ℓ => exists x, ℓ = LUndo x) ls.

    Lemma unloaded_simV β A1 A2 (HA : AccS β A1 A2) :
      forall γ1 γ2 n1 n2 f1 f2 w1 w2 z,
      Rel β γ1 γ2 -> β n1 n2 -> fibers γ1 n1 = Some f1 -> fibers γ2 n2 = Some f2 ->
      life f1 = Unloading Σ A1 w1 z -> life f2 = Unloading Σ A2 w2 z -> A1 = [] -> FreeR β A2 ->
      SimU β (set_life Σ γ1 n1 f1 (Inactive Σ z)) γ2 n2 w2.
    Proof.
      induction HA as [|u1' u2 a1' a2 Hu Ha _|k p t g a1' a2 Hg Ha _|k p t g a1' a2 Hg Ha IH
                      |k p a1' a2 Hg Ha _|k p a1' a2 Hg Ha IH];
        intros γ1 γ2 n1 n2 f1 f2 w1 w2 z H Hn E1 E2 L1 L2 EA F2; try discriminate.
      - pose proof (fibs_of _ _ _ _ _ _ _ H Hn E1 E2) as Hf.
        exists [], γ2, (set_life Σ γ2 n2 f2 (Inactive Σ z)), f2, z.
        split; [constructor|]; split; [reflexivity|]; split; [exact E2|]; split; [exact L2|].
        split; [cbn [step]; rewrite E2, L2; reflexivity|].
        split; [apply rel_set_life; auto; cbn; auto | constructor].
      - subst a1'; destruct (catch_undo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z H Hn E1 E2 L1 L2 Hg Ha
                               (fun _ _ Hin => match Hin with end) (free_tail2 _ _ _ F2) eq_refl)
          as (γ2m & Hst & Hm & Em).
        destruct (IH _ _ _ _ _ _ _ _ _ Hm Hn E1 Em L1 eq_refl eq_refl (free_tail2 _ _ _ F2))
          as (ls & γ2a & γ2' & f2a & z' & Hls & Hr & Ea & La & Hs & H' & Hu).
        exists (LUndo n2 :: ls), γ2a, γ2', f2a, z'; split; [constructor; [exists n2; right; reflexivity | exact Hls]|].
        split; [cbn [run_labels]; rewrite Hst; exact Hr|].
        split; [exact Ea|]; split; [exact La|]; split; [exact Hs|]; split; [exact H'|].
        constructor; [exists n2; reflexivity | exact Hu].
      - subst a1'; destruct (catch_prov _ _ _ _ _ _ _ _ _ _ _ _ _ z H Hn E1 E2 L1 L2 Hg Ha
                               (fun _ _ Hin => match Hin with end) F2 eq_refl)
          as (γ2m & Hst & Hm & Em).
        destruct (IH _ _ _ _ _ _ _ _ _ Hm Hn E1 Em L1 eq_refl eq_refl (free_tail2 _ _ _ F2))
          as (ls & γ2a & γ2' & f2a & z' & Hls & Hr & Ea & La & Hs & H' & Hu).
        exists (LUndo n2 :: ls), γ2a, γ2', f2a, z'; split; [constructor; [exists n2; right; reflexivity | exact Hls]|].
        split; [cbn [run_labels]; rewrite Hst; exact Hr|].
        split; [exact Ea|]; split; [exact La|]; split; [exact Hs|]; split; [exact H'|].
        constructor; [exists n2; reflexivity | exact Hu].
    Qed.

    Lemma unloaded_stepV β γ1 γ2 n1 f1 w1 z γ1' : WF2 γ2 -> Rel β γ1 γ2 ->
      fibers γ1 n1 = Some f1 -> life f1 = Unloading Σ [] w1 z -> step1 γ1 (LUnloaded n1) = Some γ1' ->
      exists n2 f2 A2 w2, β n1 n2 /\ fibers γ2 n2 = Some f2 /\ life f2 = Unloading Σ A2 w2 z /\
        ViewR β w1 w2 /\ SimU β γ1' γ2 n2 w2.
    Proof.
      intros W2 H E1 L1 Hs; cbn [step] in Hs; rewrite E1, L1 in Hs; injection Hs as <-.
      destruct (pair_of _ _ _ _ _ H E1) as (m & f2 & Hm & E2 & Hf).
      pose proof Hf as (_ & _ & _ & Hl); rewrite L1 in Hl.
      destruct (life f2) as [z'|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction.
      destruct Hl as (Ha & Hw & <-).
      pose proof (free_of2 _ _ _ _ _ W2 H E2) as F2; rewrite L2 in F2.
      exists m, f2, a2, w2; split; [exact Hm|]; split; [exact E2|]; split; [exact L2|]; split; [exact Hw|].
      exact (unloaded_simV _ _ _ Ha γ1 γ2 n1 m f1 f2 w1 w2 z H Hm E1 E2 L1 L2 eq_refl F2).
    Qed.

    (** [O-Reset] is matched at once. *)
    Lemma reset_sim β γ1 γ2 n m γ1' : Rel β γ1 γ2 -> β n m -> step1 γ1 (OReset n) = Some γ1' ->
      exists γ2', step2 γ2 (OReset m) = Some γ2' /\ Rel β γ1' γ2'.
    Proof.
      intros H Hm Hs; cbn [step] in Hs.
      destruct (fibers γ1 n) as [f1|] eqn:E1; [|discriminate].
      pose proof (r_fib _ _ _ H _ _ Hm) as Hf; rewrite E1 in Hf.
      destruct (fibers γ2 m) as [f2|] eqn:E2; cbn in Hf; [|contradiction].
      pose proof Hf as (Hc & Hp & Hd & Hl).
      destruct (life f1) as [[z|]|P a w|a w|a w z] eqn:L1; try discriminate; injection Hs as <-.
      destruct (life f2) as [[z'|]|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction; try discriminate.
      eexists; split; [cbn [step]; rewrite E2, L2; reflexivity|].
      apply rel_set_life; auto; cbn; auto.
    Qed.

    (** *** Executions *)
    Lemma run2_app γ ls1 ls2 :
      run2 γ (ls1 ++ ls2) = match run2 γ ls1 with Some γ' => run2 γ' ls2 | None => None end.
    Proof.
      revert γ; induction ls1 as [|ℓ ls1 IH]; intros γ; cbn [run_labels app]; [reflexivity|].
      destruct (step2 γ ℓ); [apply IH | reflexivity].
    Qed.

    Lemma run_wf (prog : C -> Component) γ ls γ' :
      Preservation.WF K_eq_dec Σ prog γ -> run_labels K_eq_dec Σ prog γ ls = Some γ' ->
      Preservation.WF K_eq_dec Σ prog γ'.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; intros γ W; cbn [run_labels]; [intros [= <-]; exact W|].
      destruct (step K_eq_dec Σ prog γ ℓ) as [γm|] eqn:Hs; [|discriminate].
      apply IH; exact (Preservation.preservation _ _ _ _ _ _ W Hs).
    Qed.

    (** Every left execution is matched by a right one, with related end
        states; the left external steps match the right ones in order. *)
    Theorem run_sim ls1 : forall β γ1 γ2 γ1', WF1 γ1 -> WF2 γ2 -> Rel β γ1 γ2 ->
      run_labels K_eq_dec Σ prog1 γ1 ls1 = Some γ1' ->
      exists β' ls2 γ2', Incl β β' /\ run2 γ2 ls2 = Some γ2' /\ Rel β' γ1' γ2' /\ TraceR β' ls1 ls2.
    Proof.
      induction ls1 as [|ℓ ls1 IH]; intros β γ1 γ2 γ1' W1 W2 H Hrun; cbn [run_labels] in Hrun.
      - injection Hrun as <-; exists β, [], γ2.
        split; [apply incl_refl | split; [reflexivity | split; [exact H | constructor]]].
      - destruct (step1 γ1 ℓ) as [γm|] eqn:Hs; [|discriminate].
        destruct (step_sim _ _ _ _ _ W1 W2 H Hs) as (β1 & ls & γ2m & I1 & Hls & Hr1 & Hc & _).
        assert (Hx : exists lsx, run2 γ2 lsx = Some γ2m /\
                       forall β' tr1 tr2, Incl β1 β' -> TraceR β' tr1 tr2 -> TraceR β' (ℓ :: tr1) (lsx ++ tr2)).
        { destruct Hc as [[Hi Hc]|(ℓ2 & Hl & Hc)]; [exists ls | exists (ls ++ [ℓ2])]; split; auto;
            intros β' tr1 tr2 I Ht.
          - apply trace_internals; auto; apply TR_L; auto.
          - rewrite <- app_assoc; apply trace_internals; auto; cbn; apply TR_ext; auto.
            eapply labelr_mono; eauto. }
        destruct Hx as (lsx & Hrx & Htr).
        pose proof (Preservation.preservation _ _ _ _ _ _ W1 Hs) as W1m.
        pose proof (run_wf _ _ _ _ W2 Hrx) as W2m.
        destruct (IH _ _ _ _ W1m W2m Hr1 Hrun) as (β' & ls2 & γ2' & I & Hr2 & Hr & Ht).
        exists β', (lsx ++ ls2), γ2'; split; [eapply incl_trans; eauto|].
        split; [rewrite run2_app, Hrx; exact Hr2|].
        split; [exact Hr|]; apply Htr; auto.
    Qed.

    Theorem subst_skip ls1 γ1 :
      run_labels K_eq_dec Σ prog1 (@init K Σ C) ls1 = Some γ1 ->
      exists β ls2 γ2, run2 (@init K Σ C) ls2 = Some γ2 /\ Rel β γ1 γ2 /\ TraceR β ls1 ls2.
    Proof.
      intros Hrun.
      destruct (run_sim ls1 empty _ _ _ (Preservation.wf_init _ _ _) (Preservation.wf_init _ _ _) rel_init Hrun)
        as (β & ls2 & γ2 & _ & H2 & Hr & Ht).
      exists β, ls2, γ2; auto.
    Qed.

    (** *** Settled and quiet states

        [settled] admits only Inactive and Active fibers, which carry no
        pending skips: it holds on both sides at once. *)
    Lemma settled_fiber_S β γ1 γ2 n1 n2 f1 f2 : Rel β γ1 γ2 -> β n1 n2 -> FibS β f1 f2 ->
      (Progress.settled_fiber Σ prog1 γ1 n1 f1 <-> Progress.settled_fiber Σ prog2 γ2 n2 f2).
    Proof.
      intros H Hn (Hc & Hp & Hd & Hl); unfold Progress.settled_fiber.
      pose proof (target_S _ _ _ H Hcat _ _ Hn) as Ht.
      destruct (life f1) as [[e1|]|P1 a1 w1|a1 w1|a1 w1 z1], (life f2) as [[e2|]|P2 a2 w2|a2 w2|a2 w2 z2];
        cbn in Hl; try contradiction; try discriminate; try tauto.
      - rewrite Hd; tauto.
      - rewrite Hd; destruct (target Σ prog1 γ1 n1), (target Σ prog2 γ2 n2); cbn in Ht; try contradiction;
          split; intros [? E]; split; auto; discriminate.
      - destruct Hl as (_ & Hw).
        destruct (target Σ prog1 γ1 n1) as [t1|], (target Σ prog2 γ2 n2) as [t2|]; cbn in Ht; try contradiction;
          [|split; intros; discriminate].
        pose proof (viewr_eq _ _ _ H _ _ _ _ Hw Ht) as E.
        split; intros E'; injection E' as E'; f_equal; symmetry; apply E; symmetry; exact E'.
    Qed.

    Theorem rel_settled β γ1 γ2 : Rel β γ1 γ2 ->
      (Progress.settled Σ prog1 γ1 <-> Progress.settled Σ prog2 γ2).
    Proof.
      intros H; unfold Progress.settled; split; intros S.
      - intros n2 f2 E2; destruct (r_dom2 _ _ _ H _ _ E2) as [n1 Hn].
        pose proof (r_fib _ _ _ H _ _ Hn) as Hf; rewrite E2 in Hf.
        destruct (fibers γ1 n1) as [f1|] eqn:E1; cbn in Hf; [|contradiction].
        apply (settled_fiber_S _ _ _ _ _ _ _ H Hn Hf), S, E1.
      - intros n1 f1 E1; destruct (pair_of _ _ _ _ _ H E1) as (n2 & f2 & Hn & E2 & Hf).
        apply (settled_fiber_S _ _ _ _ _ _ _ H Hn Hf), S, E2.
    Qed.

    (** [quiet] is not reached at once: an Unloading fiber of the right side
        may still hold undo items of skipped operations above its first
        matched one. [NoPendAt] says it does not, where the left side is
        not held. *)
    Definition HeadOK β (A1 A2 : list Undo) : Prop :=
      (A1 = [] /\ A2 = []) \/
      (exists u1 u2 a1 a2, A1 = u1 :: a1 /\ A2 = u2 :: a2 /\ UndoS β u1 u2 /\ AccS β a1 a2) \/
      (exists k p t g a1, A1 = UOp Σ k p t g :: a1 /\ AccS β a1 A2) \/
      (exists k p a1, A1 = UProv Σ k p :: a1 /\ G k = true /\ AccS β a1 A2).

    Definition NoPendAt β (γ1 γ2 : State) n2 : Prop :=
      forall n1 f1 f2 A1 A2 w1 w2 z1 z2, β n1 n2 ->
        fibers γ1 n1 = Some f1 -> fibers γ2 n2 = Some f2 ->
        life f1 = Unloading Σ A1 w1 z1 -> life f2 = Unloading Σ A2 w2 z2 ->
        held Σ γ1 n1 A1 = false -> HeadOK β A1 A2.

    Lemma nopend_frame β γ1 γ2 γ2' n2 : fibers γ2' n2 = fibers γ2 n2 ->
      NoPendAt β γ1 γ2 n2 -> NoPendAt β γ1 γ2' n2.
    Proof. intros E N n1 f1 f2 A1 A2 w1 w2 z1 z2 Hn E1 E2; rewrite E in E2; eapply N; eauto. Qed.

    Lemma lundo_frame (prog : C -> Component) γ n γ' :
      step K_eq_dec Σ prog γ (LUndo n) = Some γ' ->
      next γ' = next γ /\ forall m, m <> n -> fibers γ' m = fibers γ m.
    Proof.
      intros Hs; cbn [step] in Hs.
      repeat match type of Hs with
             | context [match ?e with _ => _ end] => destruct e eqn:?; try discriminate
             | context [undo_step _ _ _ _ _ ?u _ _ _] => destruct u; cbn [undo_step] in Hs
             end.
      all: injection Hs as <-; split; [reflexivity|]; intros x Hx; cbn; unfold fupd;
           destruct (Nat.eqb_spec x n); [contradiction | reflexivity].
    Qed.

    (** Catching up takes only [L-Undo] steps. *)
    Definition UndoL (ℓ : Label) : Prop := exists x, ℓ = LUndo x.

    Lemma headok_catch β A1 A2 (HA : AccS β A1 A2) :
      forall γ1 γ2 n1 n2 f1 f2 w1 w2 z, Rel β γ1 γ2 -> β n1 n2 ->
      fibers γ1 n1 = Some f1 -> fibers γ2 n2 = Some f2 ->
      life f1 = Unloading Σ A1 w1 z -> life f2 = Unloading Σ A2 w2 z -> held Σ γ1 n1 A1 = false ->
      FreeL β A1 -> FreeR β A2 ->
      exists ls γ2' A2' f2', Forall UndoL ls /\ run2 γ2 ls = Some γ2' /\ Rel β γ1 γ2' /\
        next γ2' = next γ2 /\ fibers γ2' n2 = Some f2' /\ life f2' = Unloading Σ A2' w2 z /\
        HeadOK β A1 A2' /\ (forall m, m <> n2 -> fibers γ2' m = fibers γ2 m).
    Proof.
      induction HA as [|u1 u2 a1 a2 Hu Ha _|k p t g a1 a2 Hg Ha _|k p t g a1 a2 Hg Ha IH
                      |k p a1 a2 Hg Ha _|k p a1 a2 Hg Ha IH];
        intros γ1 γ2 n1 n2 f1 f2 w1 w2 z H Hn E1 E2 L1 L2 Hh F1 F2.
      1-3,5: exists [], γ2; eexists; exists f2; split; [constructor|]; split; [reflexivity|]; split; [exact H|];
             split; [reflexivity|]; split; [exact E2|]; split; [exact L2|]; split; [|reflexivity].
      - left; auto.
      - right; left; exists u1, u2, a1, a2; auto.
      - right; right; left; exists k, p, t, g, a1; auto.
      - right; right; right; exists k, p, a1; auto.
      - destruct (catch_undo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z H Hn E1 E2 L1 L2 Hg Ha F1 (free_tail2 _ _ _ F2) Hh)
          as (γ2m & Hst & Hm & Em).
        destruct (lundo_frame _ _ _ _ Hst) as [Nm Fm].
        destruct (IH _ _ _ _ _ _ _ _ _ Hm Hn E1 Em L1 eq_refl Hh F1 (free_tail2 _ _ _ F2))
          as (ls & γ2' & A2' & f2' & Hls & Hr & H' & N' & E' & L' & Ok & F').
        exists (LUndo n2 :: ls), γ2', A2', f2'; split; [constructor; [exists n2; reflexivity | exact Hls]|].
        split; [cbn [run_labels]; rewrite Hst; exact Hr|]; split; [exact H'|].
        split; [rewrite N'; exact Nm|]; split; [exact E'|]; split; [exact L'|]; split; [exact Ok|].
        intros m Hne; rewrite F', Fm; auto.
      - destruct (catch_prov _ _ _ _ _ _ _ _ _ _ _ _ _ z H Hn E1 E2 L1 L2 Hg Ha F1 F2 Hh)
          as (γ2m & Hst & Hm & Em).
        destruct (lundo_frame _ _ _ _ Hst) as [Nm Fm].
        destruct (IH _ _ _ _ _ _ _ _ _ Hm Hn E1 Em L1 eq_refl Hh F1 (free_tail2 _ _ _ F2))
          as (ls & γ2' & A2' & f2' & Hls & Hr & H' & N' & E' & L' & Ok & F').
        exists (LUndo n2 :: ls), γ2', A2', f2'; split; [constructor; [exists n2; reflexivity | exact Hls]|].
        split; [cbn [run_labels]; rewrite Hst; exact Hr|]; split; [exact H'|].
        split; [rewrite N'; exact Nm|]; split; [exact E'|]; split; [exact L'|]; split; [exact Ok|].
        intros m Hne; rewrite F', Fm; auto.
    Qed.

    Lemma fiber_catch β γ1 γ2 n2 : WF1 γ1 -> WF2 γ2 -> Rel β γ1 γ2 ->
      exists ls γ2', Forall UndoL ls /\ run2 γ2 ls = Some γ2' /\ Rel β γ1 γ2' /\
        next γ2' = next γ2 /\ NoPendAt β γ1 γ2' n2 /\ (forall m, m <> n2 -> fibers γ2' m = fibers γ2 m).
    Proof.
      intros W1 W2 H.
      assert (Stay : NoPendAt β γ1 γ2 n2 ->
                exists ls γ2', Forall UndoL ls /\ run2 γ2 ls = Some γ2' /\ Rel β γ1 γ2' /\
                  next γ2' = next γ2 /\ NoPendAt β γ1 γ2' n2 /\ (forall m, m <> n2 -> fibers γ2' m = fibers γ2 m)).
      { intros N; exists [], γ2; split; [constructor|]; split; [reflexivity|]; split; [exact H|].
        split; [reflexivity|]; split; [exact N | intros; reflexivity]. }
      destruct (fibers γ2 n2) as [f2|] eqn:E2;
        [|apply Stay; intros n1' f1' f2' A1 A2 w1 w2 z1 z2 _ _ E; rewrite E2 in E; discriminate].
      destruct (r_dom2 _ _ _ H _ _ E2) as [n1 Hn].
      pose proof (r_fib _ _ _ H _ _ Hn) as Hf; rewrite E2 in Hf.
      destruct (fibers γ1 n1) as [f1|] eqn:E1; cbn in Hf; [|contradiction].
      pose proof Hf as (_ & _ & _ & Hl).
      assert (Uniq : forall n1' f1' f2' A1 A2 w1 w2 z1 z2, β n1' n2 -> fibers γ1 n1' = Some f1' ->
                fibers γ2 n2 = Some f2' -> life f1' = Unloading Σ A1 w1 z1 -> life f2' = Unloading Σ A2 w2 z2 ->
                f1' = f1 /\ f2' = f2 /\ life f1 = Unloading Σ A1 w1 z1 /\ life f2 = Unloading Σ A2 w2 z2 /\ n1' = n1).
      { intros n1' f1' f2' A1 A2 w1 w2 z1 z2 Hn' E1' E2' L1' L2'.
        pose proof (r_inj _ _ _ H _ _ _ Hn' Hn) as ->; rewrite E1 in E1'; rewrite E2 in E2'.
        injection E1' as <-; injection E2' as <-; auto. }
      destruct (life f2) as [z|P2 a2 w2|a2 w2|A2 w2 z2] eqn:L2;
        try (apply Stay; intros n1' f1' f2' A1 A2 w1 w2' z1 z2 Hn' E1' E2' L1' L2' _;
             destruct (Uniq _ _ _ _ _ _ _ _ _ Hn' E1' E2' L1' L2') as (_ & _ & _ & L & _); discriminate).
      destruct (life f1) as [z|P1 a1 w1|a1 w1|A1 w1 z1] eqn:L1; cbn in Hl; try contradiction.
      destruct Hl as (Ha & _ & <-).
      destruct (held Σ γ1 n1 A1) eqn:Hh.
      { apply Stay; intros n1' f1' f2' A1' A2' w1' w2' z1' z2' Hn' E1' E2' L1' L2' Hh'.
        destruct (Uniq _ _ _ _ _ _ _ _ _ Hn' E1' E2' L1' L2') as (-> & -> & L & _ & ->).
        injection L as <- _ _; rewrite Hh in Hh'; discriminate. }
      pose proof (free_of1 _ _ _ _ _ W1 H E1) as F1; pose proof (free_of2 _ _ _ _ _ W2 H E2) as F2.
      rewrite L1 in F1; rewrite L2 in F2.
      destruct (headok_catch _ _ _ Ha _ _ _ _ _ _ _ _ _ H Hn E1 E2 L1 L2 Hh F1 F2)
        as (ls & γ2' & A2' & f2' & Hls & Hr & H' & N' & E' & L' & Ok & F').
      exists ls, γ2'; split; [exact Hls|]; split; [exact Hr|]; split; [exact H'|]; split; [exact N'|].
      split; [|exact F'].
      intros n1' f1' f2'' A1' A2'' w1' w2' z1' z2' Hn' E1' E2' L1' L2' Hh'.
      pose proof (r_inj _ _ _ H _ _ _ Hn' Hn) as ->; rewrite E1 in E1'; injection E1' as <-.
      rewrite E' in E2'; injection E2' as <-.
      rewrite L1 in L1'; injection L1' as <- _ _; rewrite L' in L2'; injection L2' as <- _ _; exact Ok.
    Qed.

    Lemma all_catch L : forall β γ1 γ2, WF1 γ1 -> WF2 γ2 -> Rel β γ1 γ2 ->
      exists ls γ2', Forall UndoL ls /\ run2 γ2 ls = Some γ2' /\ Rel β γ1 γ2' /\
        next γ2' = next γ2 /\ forall n2, In n2 L -> NoPendAt β γ1 γ2' n2.
    Proof.
      induction L as [|a L IH]; intros β γ1 γ2 W1 W2 H.
      - exists [], γ2; split; [constructor|]; split; [reflexivity|]; split; [exact H|].
        split; [reflexivity | intros _ []].
      - destruct (IH _ _ _ W1 W2 H) as (ls1 & γ2a & F1 & R1 & Ha & N1 & P1).
        destruct (fiber_catch _ _ _ a W1 (run_wf _ _ _ _ W2 R1) Ha) as (ls2 & γ2b & F2 & R2 & Hb & N2 & P2 & Fr).
        exists (ls1 ++ ls2), γ2b; split; [apply Forall_app; auto|].
        split; [rewrite run2_app, R1; exact R2|]; split; [exact Hb|]; split; [congruence|].
        intros n2 [<-|Hin]; [exact P2|].
        destruct (Nat.eq_dec n2 a) as [->|Hne]; [exact P2|].
        apply (nopend_frame _ _ γ2a); [apply Fr, Hne | apply P1, Hin].
    Qed.

    Lemma loading_not_quiet γ1 n f P a w :
      quiet K_eq_dec Σ prog1 γ1 -> fibers γ1 n = Some f -> life f = Loading Σ P a w -> False.
    Proof.
      intros Q E L.
      pose proof (Q n (LStep n) ltac:(cbn; tauto)) as Hs; pose proof (Q n (LDivert n) ltac:(cbn; tauto)) as Hd.
      cbn [step] in Hs, Hd; rewrite E, L in Hs, Hd.
      destruct (target_is K_eq_dec Σ prog1 γ1 n w) eqn:T; [|discriminate].
      destruct P; cbn [may_step] in Hs; try rewrite T in Hs; discriminate.
    Qed.

    Lemma uop_undo_some (γ : State) n (f : Fiber) k p t g acc w z :
      exists γ', undo_step K_eq_dec Σ γ n f (UOp Σ k p t g) acc w z = Some γ'.
    Proof.
      cbn [undo_step]; destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; eexists; reflexivity.
    Qed.

    (** A quiet left state, related to a right state with nothing pending,
        makes the right state quiet. *)
    Lemma uprov_undo_some (γ : State) n (f : Fiber) k p acc w z : relied Σ γ n p = false ->
      exists γ', undo_step K_eq_dec Σ γ n f (UProv Σ k p) acc w z = Some γ'.
    Proof.
      intros Hr; cbn [undo_step]; rewrite Hr.
      destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; eexists; reflexivity.
    Qed.

    Lemma quiet_transfer β γ1 γ2 : WF1 γ1 -> WF2 γ2 -> quiet K_eq_dec Σ prog1 γ1 -> Rel β γ1 γ2 ->
      (forall n2, NoPendAt β γ1 γ2 n2) -> quiet K_eq_dec Σ prog2 γ2.
    Proof.
      intros W1 W2 Q H N n ℓ Hin.
      destruct (step2 γ2 ℓ) as [γ2'|] eqn:Hs; [exfalso|reflexivity].
      assert (Ex : exists f2, fibers γ2 n = Some f2).
      { cbn in Hin; destruct (fibers γ2 n) as [f2|] eqn:E; [eauto|].
        exfalso; repeat destruct Hin as [<-|Hin]; try contradiction; cbn [step] in Hs; rewrite E in Hs; discriminate. }
      destruct Ex as (f2 & E2).
      destruct (r_dom2 _ _ _ H _ _ E2) as [n1 Hn].
      pose proof (r_fib _ _ _ H _ _ Hn) as Hf; rewrite E2 in Hf.
      destruct (fibers γ1 n1) as [f1|] eqn:E1; cbn in Hf; [|contradiction].
      pose proof Hf as (Hc & Hp & Hd & Hl).
      assert (No1 : forall ℓ1, In ℓ1 (lifecycle_labels n1) -> step1 γ1 ℓ1 = None) by (intros ℓ1 Hin1; exact (Q n1 ℓ1 Hin1)).
      destruct (life f1) as [z1|P1 a1 w1|a1 w1|A1 w1 z1] eqn:L1;
        [| exact (loading_not_quiet _ _ _ _ _ _ Q E1 L1) | |];
        destruct (life f2) as [z2|P2 a2 w2|a2 w2|A2 w2 z2] eqn:L2; cbn in Hl; try contradiction.
      - (* Inactive *)
        subst z2; cbn in Hin; repeat destruct Hin as [<-|Hin]; try contradiction;
          cbn [step] in Hs; rewrite E2, L2 in Hs; try discriminate.
        + (* LBegin *)
          pose proof (target_S _ _ _ H Hcat _ _ Hn) as Ht.
          destruct z1; [discriminate|].
          destruct (target Σ prog2 γ2 n) as [t2|] eqn:T2; [|discriminate].
          destruct (target Σ prog1 γ1 n1) as [t1|] eqn:T1; cbn in Ht; [|contradiction].
          pose proof (No1 (LBegin n1) ltac:(cbn; tauto)) as X; cbn [step] in X; rewrite E1, L1, T1 in X; discriminate.
        + (* LRemove *)
          rewrite <- Hd, <- (has_child_S _ _ _ H _ _ Hn) in Hs.
          pose proof (No1 (LRemove n1) ltac:(cbn; tauto)) as X; cbn [step] in X; rewrite E1, L1 in X.
          destruct (disposed f1 && negb (has_child Σ γ1 n1)); discriminate.
      - (* Active *)
        destruct Hl as (Ha & Hw).
        cbn in Hin; repeat destruct Hin as [<-|Hin]; try contradiction;
          cbn [step] in Hs; rewrite E2, L2 in Hs; try discriminate.
        (* LLeave *)
        rewrite <- (target_is_S _ _ _ H Hcat _ _ _ _ Hn Hw) in Hs.
        pose proof (No1 (LLeave n1) ltac:(cbn; tauto)) as X; cbn [step] in X; rewrite E1, L1 in X.
        destruct (target_is K_eq_dec Σ prog1 γ1 n1 w1); discriminate.
      - (* Unloading *)
        destruct Hl as (Ha & Hw & <-).
        pose proof (free_of1 _ _ _ _ _ W1 H E1) as F1; pose proof (free_of2 _ _ _ _ _ W2 H E2) as F2.
        rewrite L1 in F1; rewrite L2 in F2; cbn in F1, F2.
        assert (Hheld : held Σ γ2 n A2 = held Σ γ1 n1 A1) by (symmetry; exact (held_S _ _ _ H _ _ _ _ Hn Ha F1 F2)).
        cbn in Hin; repeat destruct Hin as [<-|Hin]; try contradiction;
          cbn [step] in Hs; rewrite E2, L2 in Hs; try discriminate.
        + (* LUndo *)
          destruct A2 as [|u2 a2]; [discriminate|].
          rewrite Hheld in Hs; destruct (held Σ γ1 n1 A1) eqn:Hh; [discriminate|].
          destruct (N n n1 f1 f2 A1 (u2 :: a2) w1 w2 z1 z1 Hn E1 E2 L1 L2 Hh)
            as [[_ E]|[(u1 & u2' & a1 & a2' & -> & E & Hu & Ha')|[(k & p & t & g & a1 & -> & Ha')|(k & p & a1 & -> & Hgk & Ha')]]];
            [discriminate| | |].
          * injection E as <- <-.
            pose proof (undo_step_S _ _ _ _ _ _ _ _ _ _ _ _ _ z1 H Hn Hf Hu Ha' Hw) as Hr; rewrite Hs in Hr.
            pose proof (No1 (LUndo n1) ltac:(cbn; tauto)) as X; cbn [step] in X; rewrite E1, L1, Hh in X.
            rewrite X in Hr; exact Hr.
          * destruct (uop_undo_some γ1 n1 f1 k p t g a1 w1 z1) as (γx & Ex).
            pose proof (No1 (LUndo n1) ltac:(cbn; tauto)) as X; cbn [step] in X; rewrite E1, L1, Hh, Ex in X; discriminate.
          * destruct (uprov_undo_some γ1 n1 f1 k p a1 w1 z1 (relied_free1 _ _ _ H n1 p (F1 k p (or_introl eq_refl) Hgk)))
              as (γx & Ex).
            pose proof (No1 (LUndo n1) ltac:(cbn; tauto)) as X; cbn [step] in X; rewrite E1, L1, Hh, Ex in X; discriminate.
        + (* LRetireChild *)
          destruct A2 as [|[| |m2] a2]; try discriminate.
          destruct (fibers γ2 m2) as [g2|] eqn:Eg2; [|discriminate].
          rewrite Hheld in Hs.
          destruct (held Σ γ1 n1 A1) eqn:Hh; [discriminate|].
          destruct (disposed g2) eqn:Hdg; [discriminate|].
          destruct (N n n1 f1 f2 A1 _ w1 w2 z1 z1 Hn E1 E2 L1 L2 Hh)
            as [[_ E]|[(u1 & u2' & a1 & a2' & -> & E & Hu & Ha')|[(k & p & t & g & a1 & -> & Ha')|(k & p & a1 & -> & Hgk & Ha')]]];
            [discriminate| | |].
          * injection E as <- <-; destruct u1 as [| |m1]; cbn in Hu; try contradiction.
            pose proof (r_fib _ _ _ H _ _ Hu) as Hm; rewrite Eg2 in Hm.
            destruct (fibers γ1 m1) as [g1|] eqn:Eg1; cbn in Hm; [|contradiction].
            destruct Hm as (_ & _ & Hdm & _).
            pose proof (No1 (LRetireChild n1) ltac:(cbn; tauto)) as X; cbn [step] in X;
              rewrite E1, L1, Eg1, Hh, Hdm, Hdg in X; discriminate.
          * destruct (uop_undo_some γ1 n1 f1 k p t g a1 w1 z1) as (γx & Ex).
            pose proof (No1 (LUndo n1) ltac:(cbn; tauto)) as X; cbn [step] in X; rewrite E1, L1, Hh, Ex in X; discriminate.
          * destruct (uprov_undo_some γ1 n1 f1 k p a1 w1 z1 (relied_free1 _ _ _ H n1 p (F1 k p (or_introl eq_refl) Hgk)))
              as (γx & Ex).
            pose proof (No1 (LUndo n1) ltac:(cbn; tauto)) as X; cbn [step] in X; rewrite E1, L1, Hh, Ex in X; discriminate.
        + (* LUnloaded *)
          destruct A2 as [|u2 a2]; [|discriminate].
          assert (Hh : held Σ γ1 n1 A1 = false) by (rewrite <- Hheld; reflexivity).
          destruct (N n n1 f1 f2 A1 [] w1 w2 z1 z1 Hn E1 E2 L1 L2 Hh)
            as [[-> _]|[(u1 & u2' & a1 & a2' & _ & E & _)|[(k & p & t & g & a1 & -> & Ha')|(k & p & a1 & -> & Hgk & Ha')]]];
            [|discriminate| |].
          * pose proof (No1 (LUnloaded n1) ltac:(cbn; tauto)) as X; cbn [step] in X; rewrite E1, L1 in X; discriminate.
          * destruct (uop_undo_some γ1 n1 f1 k p t g a1 w1 z1) as (γx & Ex).
            pose proof (No1 (LUndo n1) ltac:(cbn; tauto)) as X; cbn [step] in X; rewrite E1, L1, Hh, Ex in X; discriminate.
          * destruct (uprov_undo_some γ1 n1 f1 k p a1 w1 z1 (relied_free1 _ _ _ H n1 p (F1 k p (or_introl eq_refl) Hgk)))
              as (γx & Ex).
            pose proof (No1 (LUndo n1) ltac:(cbn; tauto)) as X; cbn [step] in X; rewrite E1, L1, Hh, Ex in X; discriminate.
    Qed.

    (** Catching up: when the left side is quiet, the right side reaches a
        quiet state by internal steps alone, still related. *)
    Theorem catch_up_undo β γ1 γ2 : WF1 γ1 -> WF2 γ2 -> quiet K_eq_dec Σ prog1 γ1 -> Rel β γ1 γ2 ->
      exists ls γ2', Forall UndoL ls /\ run2 γ2 ls = Some γ2' /\ Rel β γ1 γ2' /\
        quiet K_eq_dec Σ prog2 γ2'.
    Proof.
      intros W1 W2 Q H.
      destruct (all_catch (names Σ γ2) _ _ _ W1 W2 H) as (ls & γ2' & F & Hr & H' & N & P).
      exists ls, γ2'; split; [exact F|]; split; [exact Hr|]; split; [exact H'|].
      apply (quiet_transfer β γ1 γ2' W1 (run_wf _ _ _ _ W2 Hr) Q H'); intros n2.
      destruct (fibers γ2' n2) as [f2|] eqn:E2.
      - apply P; unfold names; apply in_seq.
        destruct (r_dom2 _ _ _ H' _ _ E2) as [n1 Hn]; pose proof (r_lt _ _ _ H' _ _ Hn); lia.
      - intros n1 f1 f2 A1 A2 w1 w2 z1 z2 _ _ E; rewrite E2 in E; discriminate.
    Qed.

    Theorem catch_up β γ1 γ2 : WF1 γ1 -> WF2 γ2 -> quiet K_eq_dec Σ prog1 γ1 -> Rel β γ1 γ2 ->
      exists ls γ2', Forall Internal ls /\ run2 γ2 ls = Some γ2' /\ Rel β γ1 γ2' /\
        quiet K_eq_dec Σ prog2 γ2'.
    Proof.
      intros W1 W2 Q H; destruct (catch_up_undo β γ1 γ2 W1 W2 Q H) as (ls & γ2' & F & Hr & H' & Q').
      exists ls, γ2'; split; [|auto].
      apply (Forall_impl _ (fun ℓ (Hu : UndoL ℓ) => let (x, E) := Hu in ex_intro _ x (or_intror E)) F).
    Qed.

    Lemma trace_app_internal β tr1 tr2 ls : TraceR β tr1 tr2 -> Forall Internal ls ->
      TraceR β tr1 (tr2 ++ ls).
    Proof.
      induction 1; intros F; cbn; try (constructor; auto).
      induction F; [constructor | apply TR_R; auto].
    Qed.

    (** An execution of the left catalog ending quiet is matched by one of
        the right ending quiet, both settled or neither. *)
    Theorem subst_skip_quiet ls1 γ1 :
      run_labels K_eq_dec Σ prog1 (@init K Σ C) ls1 = Some γ1 -> quiet K_eq_dec Σ prog1 γ1 ->
      exists β ls2 γ2, run2 (@init K Σ C) ls2 = Some γ2 /\ Rel β γ1 γ2 /\ TraceR β ls1 ls2 /\
        quiet K_eq_dec Σ prog2 γ2 /\ (Progress.settled Σ prog1 γ1 <-> Progress.settled Σ prog2 γ2).
    Proof.
      intros Hrun Q.
      destruct (subst_skip ls1 γ1 Hrun) as (β & ls2 & γ2 & H2 & Hr & Ht).
      destruct (catch_up β γ1 γ2 (run_wf _ _ _ _ (Preservation.wf_init _ _ _) Hrun)
                  (run_wf _ _ _ _ (Preservation.wf_init _ _ _) H2) Q Hr) as (ls & γ2' & F & H3 & Hr' & Q').
      exists β, (ls2 ++ ls), γ2'; split; [rewrite run2_app, H2; exact H3|].
      split; [exact Hr'|]; split; [apply trace_app_internal; auto|]; split; [exact Q'|].
      exact (rel_settled _ _ _ Hr').
    Qed.

  End Steps.

  (** ** What the two sides agree on *)
  Lemma rel_nofailed β γ1 γ2 : Rel β γ1 γ2 ->
    Confluence.NoFailed Σ γ1 <-> Confluence.NoFailed Σ γ2.
  Proof.
    intros H; unfold Confluence.NoFailed; split; intros N.
    - intros m f2 e E2 L2; destruct (r_dom2 _ _ _ H _ _ E2) as [n Hn].
      pose proof (r_fib _ _ _ H _ _ Hn) as Hf; rewrite E2 in Hf.
      destruct (fibers γ1 n) as [f1|] eqn:E1; cbn in Hf; [|contradiction].
      destruct Hf as (_ & _ & _ & Hl); rewrite L2 in Hl.
      apply (N n f1 e E1); destruct (life f1); cbn in Hl; try contradiction; congruence.
    - intros n f1 e E1 L1; destruct (r_dom1 _ _ _ H _ _ E1) as [m Hm].
      pose proof (r_fib _ _ _ H _ _ Hm) as Hf; rewrite E1 in Hf.
      destruct (fibers γ2 m) as [f2|] eqn:E2; cbn in Hf; [|contradiction].
      destruct Hf as (_ & _ & _ & Hl); rewrite L1 in Hl.
      apply (N m f2 e E2); destruct (life f2); cbn in Hl; try contradiction; congruence.
  Qed.

  (** Public keys: [R k] reflexive, related outputs equal, every operation
      related to itself (under any two tokens: its results do not depend
      on the token). *)
  Definition Pub (k : K) : Prop :=
    (forall s, R k s s) /\ (forall o1 o2, O k o1 o2 -> o1 = o2) /\ (forall a, OpR k a a).

  (** Shared keys: public and not solo. *)
  Definition Shared (k : K) : Prop := Pub k /\ G k = false.

  Lemma progs_refl P : Subst.OnKeys Σ Shared P -> forall D Pr H1 H2, ProgS D Pr H1 H2 P P.
  Proof.
    induction 1 as [| |k a κ Hk _ IH|k s P Hk _ IH|c P _ IH]; intros D Pr H1 H2;
      [constructor | constructor | | | constructor; auto];
      destruct Hk as ((Hrefl & Heq & Hops) & Hg).
    - constructor; [exact Hg | apply Hops|]; intros o1 o2 Ho; rewrite <- (Heq _ _ Ho); apply IH.
    - constructor; [exact Hg | apply Hrefl | apply IH].
  Qed.

  Lemma opr_admissible k : Pub k -> @Observe.Admissible Σ (R k).
  Proof.
    intros (Hrefl & Heq & Hops); split.
    - intros a t s s' Hs; pose proof (Hops a t t s s' Hs) as Ha.
      destruct (run a t s) as [[[x g] o]|], (run a t s') as [[[x' g'] o']|]; try contradiction; [|exact I].
      destruct Ha as (Hx & _ & Ho); split; [exact Hx | exact (Heq _ _ Ho)].
    - intros a t g (s0 & s0' & o & Hr) s s' Hs.
      pose proof (Hops a t t s0 s0 (Hrefl s0)) as Ha; rewrite Hr in Ha; cbn beta iota in Ha.
      destruct Ha as (_ & Hg & _); exact (Hg s s' Hs).
  Qed.

  (** On a public key the two sides' states are indistinguishable to
      every observer. *)
  Corollary rel_indist β γ1 γ2 k b1 b2 : Pub k -> G k = false -> Rel β γ1 γ2 ->
    binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> Observe.Indist (bst b1) (bst b2).
  Proof.
    intros Hk Hg H E1 E2; pose proof (rel_bind_ng _ _ _ k H Hg) as Hb; rewrite E1, E2 in Hb.
    destruct Hb as (_ & _ & Hs); exact (Observe.admissible_indist _ (opr_admissible k Hk) _ _ Hs).
  Qed.

End Skip.

(** ** The other direction, and one row replaced

    Every definition is symmetric: flipping the relations ([R k] and
    [O k] read backwards) turns a left skip into a right one. So the
    simulation from the right catalog to the left is [subst_skip] for the
    flipped relations. *)
Section Flip.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop).
  Context (G : K -> bool).

  Local Notation fR := (fun k (x y : St Σ) => R k y x).
  Local Notation fO := (fun k (x y : Out Σ) => O k y x).

  Lemma opr_flip k a1 a2 : OpR Σ R O k a1 a2 -> OpR Σ fR fO k a2 a1.
  Proof.
    intros Hop t1 t2 s1 s2 Hs; pose proof (Hop t2 t1 s2 s1 Hs) as H.
    destruct (run a2 t1 s1) as [[[x1 g1] o1]|], (run a1 t2 s2) as [[[x2 g2] o2]|]; try contradiction; auto.
    destruct H as (Hx & Hg & Ho); split; [exact Hx | split; [|exact Ho]].
    intros u1 u2 Hu; exact (Hg _ _ Hu).
  Qed.

  Lemma skipl_flip k a : SkipL Σ R k a -> SkipR Σ fR k a.
  Proof.
    intros Hs t s1 s2 H; destruct (Hs t s2 s1 H) as (x & g & o & Hr & Hx & Hg).
    exists x, g, o; split; [exact Hr | split; [exact Hx|]]; intros u1 u2 Hu; exact (Hg _ _ Hu).
  Qed.

  Lemma skipr_flip k a : SkipR Σ R k a -> SkipL Σ fR k a.
  Proof.
    intros Hs t s1 s2 H; destruct (Hs t s2 s1 H) as (x & g & o & Hr & Hx & Hg).
    exists x, g, o; split; [exact Hr | split; [exact Hx|]]; intros u1 u2 Hu; exact (Hg _ _ Hu).
  Qed.

  Lemma progs_flip D Pr H1 H2 (P1 P2 : @Prog K Σ C) :
    ProgS Σ R O G D Pr H1 H2 P1 P2 -> ProgS Σ fR fO G D Pr H2 H1 P2 P1.
  Proof.
    induction 1 as [H1 H2|H1 H2|H1 H2 k a1 a2 κ1 κ2 Hg Hop _ IH|H1 H2 k s1 s2 P1 P2 Hg Hs _ IH|H1 H2 c P1 P2 _ IH
                   |H1 H2 k a κ P2 Hk Hd Hsk _ IH|H1 H2 k a P1 κ Hk Hd Hsk _ IH
                   |H1 H2 k a κ a2 κ2 Hg Hsk _ IH|H1 H2 k a1 κ1 a κ Hg Hsk _ IH
                   |H1 H2 k s P1 P2 Hg Hin Hn Hs _ IH|H1 H2 k s P1 P2 Hg Hin Hn Hs _ IH].
    - constructor.
    - constructor.
    - constructor; [exact Hg | apply opr_flip, Hop|]; intros o1 o2 Ho; apply IH, Ho.
    - constructor; [exact Hg | exact Hs | exact IH].
    - constructor; exact IH.
    - apply PS_SkipR; auto; apply skipl_flip, Hsk.
    - apply PS_SkipL; auto; apply skipr_flip, Hsk.
    - apply PS_ReadR; auto; apply skipl_flip, Hsk.
    - apply PS_ReadL; auto; apply skipr_flip, Hsk.
    - apply PS_ProvR; auto.
    - apply PS_ProvL; auto.
  Qed.

  Lemma comps_flip (c1 c2 : @Component K Σ C) : CompS Σ R O G c1 c2 -> CompS Σ fR fO G c2 c1.
  Proof.
    intros (Hd & Hp & Hr & Hb & Hg); split; [auto|]; split; [auto|]; split; [auto|]; split.
    - rewrite <- Hd, <- Hp; apply progs_flip, Hb.
    - intros k Hk; apply Hg; rewrite Hd; exact Hk.
  Qed.

  Context (prog1 prog2 : C -> @Component K Σ C) (Hcat : forall c, CompS Σ R O G (prog1 c) (prog2 c)).

  (** Every execution of the right catalog is matched by one of the left. *)
  Theorem subst_skip_back ls2 γ2 :
    run_labels K_eq_dec Σ prog2 (@init K Σ C) ls2 = Some γ2 ->
    exists β ls1 γ1, run_labels K_eq_dec Σ prog1 (@init K Σ C) ls1 = Some γ1 /\
      Rel Σ fR fO G prog2 β γ2 γ1 /\ TraceR β ls2 ls1.
  Proof. exact (subst_skip K_eq_dec Σ fR fO G prog2 prog1 (fun c => comps_flip _ _ (Hcat c)) ls2 γ2). Qed.
End Flip.

(** Replacing the row of [c0], when the other rows touch shared keys
    only and depend on none of the solo keys [G]: executions correspond
    in both directions. *)
Theorem subst_one_skip {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y})
    (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool)
    (prog : C -> @Component K Σ C) c0 c' :
  (forall c, c <> c0 -> Subst.OnKeys Σ (Shared Σ R O G) (body Σ (prog c)) /\
                        forall k, In k (deps Σ (prog c)) -> G k = false) ->
  CompS Σ R O G (prog c0) c' ->
  let prog' := fun c => if C_eq_dec c c0 then c' else prog c in
  (forall ls1 γ1, run_labels K_eq_dec Σ prog (@init K Σ C) ls1 = Some γ1 ->
     exists β ls2 γ2, run_labels K_eq_dec Σ prog' (@init K Σ C) ls2 = Some γ2 /\
       Rel Σ R O G prog β γ1 γ2 /\ TraceR β ls1 ls2) /\
  (forall ls2 γ2, run_labels K_eq_dec Σ prog' (@init K Σ C) ls2 = Some γ2 ->
     exists β ls1 γ1, run_labels K_eq_dec Σ prog (@init K Σ C) ls1 = Some γ1 /\
       Rel Σ (fun k x y => R k y x) (fun k x y => O k y x) G prog' β γ2 γ1 /\ TraceR β ls2 ls1).
Proof.
  intros Ho Hc prog'.
  assert (Hcat : forall c, CompS Σ R O G (prog c) (prog' c)).
  { intros c; unfold prog'; destruct (C_eq_dec c c0) as [->|Hne]; [exact Hc|].
    destruct (Ho c Hne) as [Hb Hd].
    split; [auto|]; split; [auto|]; split; [auto|]; split; [apply progs_refl, Hb | exact Hd]. }
  split; [exact (subst_skip K_eq_dec Σ R O G prog prog' Hcat) | exact (subst_skip_back K_eq_dec Σ R O G prog prog' Hcat)].
Qed.
