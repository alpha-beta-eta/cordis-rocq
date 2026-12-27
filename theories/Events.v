(** * Event delivery, E0 to E3 (docs/properties/PROPERTIES.md, P3)

    Every key is an event bus ([Σ := RegBus nat], [EventBus.v]): its
    state is the ordered list of hooks, a hook is a token and a handler
    index. Its operations are the registrations [On] and [Prepend] only:
    emitting is not an operation of a body (E0), and [OnByCallback],
    whose inverse removes a hook by callback rather than by token, is
    not an inverse ([EventBus.on_by_callback_not_witnessed]; Cordis removed
    hooks by callback until 2bca227, #242, 2026-11-02, first in
    v4.0.0-rc.13, and dsh's copy until 87fda08, PR #9807, 2026-12-04; both
    now remove the hook itself: upstream 8dece7f packages/core/src/events.ts:338-346;
    dsh 9e7a095 vendor/cordis/src/events.ts:328-336).

    E0. Emitting adds no rule to the calculus. [emit_labels γ k] reads
    the hooks at [k] in order and, for each, the fiber holding the
    operation item under its token ([holder]); if that fiber is Active
    it yields [O-React n i] for the hook's handler [i]; "Active" here
    also means not being disposed, as [O-React] asks. [EmitStep] runs
    these labels, so every theorem about reactions applies as it is.

    E1. In every reachable state, each event key's hooks are exactly its
    live registrations ([hook_exact]): no token twice, every hook a
    registration still on some accumulator under the provision bound
    now, and every such registration a hook. A registration is held by
    one fiber only ([reg_holder_unique]). One hypothesis on the
    components: every provide starts with no hooks.

    The invariant [EInv] is [WF], [Recovery.Prov] and [Parts]: tokens
    and pids of operation items are below the counter, tokens are
    distinct within an accumulator and across fibers, each item was made
    by the operation logged under its token, and [HookExact]. Every step
    is a frame (no binding, log entry or item changes), an operation, a
    provide, or the undo of one or the other ([parts_step]); each case
    is a lemma ([parts_frame], [parts_op], [parts_prov], [parts_undo_op],
    [parts_undo_prov]).

    E2. An emit triggers one reaction per live registration of an
    Active fiber, in the hooks' order ([emit_exact]): the (token, fiber,
    handler) list behind [emit_labels] has no token twice and holds
    exactly those registrations, so nothing is lost, nothing doubled,
    and nothing goes to a fiber that is not Active ([emit_only_active]).
    The emit runs to the end ([emit_runs]) at any well-formed state when
    each of its handler indices names a handler that provides nothing;
    handlers the emit does not reach may provide. That the indices name handlers
    follows from the components ([emit_runs_reachable]): every operation
    item on an accumulator was made by an operation of its fiber's body,
    as the log records ([OpSrc], kept by every step, [osrc_step]).

    E3. [emit_targets_c] is the rule of both Cordis copies (upstream 8dece7f packages/core/src/events.ts:189-193;
    dsh 9e7a095 vendor/cordis/src/events.ts:242-247), every hook still registered
    whatever its fiber's state; [Examples/EmitUnload.v] runs it into an
    unloading fiber. E4 is [EventsSurv.v]. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Recovery EventBus.
From Cordis Require Dynamic ReactSurv.
Import ListNotations.

Section Events.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Local Notation Bus := (RegBus nat Nat.eq_dec).
  Context {C : Type} (prog : C -> @Component K Bus C).

  Local Notation State := (@State K Bus C).
  Local Notation Fiber := (@Fiber K Bus C).
  Local Notation Label := (@Label C).
  Local Notation step := (step K_eq_dec Bus prog).
  Local Notation WF := (WF K_eq_dec Bus prog).
  Local Notation run := (run_labels K_eq_dec Bus prog).
  Local Notation keqb := (keqb K_eq_dec).

  (** ** E0: emitting is a list of reactions *)

  (** Does this undo item record the operation under token [t] at [k]? *)
  Definition is_uop (k : K) (t : nat) (u : @Undo K Bus) : bool :=
    match u with UOp _ k' _ t' _ => keqb k' k && Nat.eqb t' t | _ => false end.

  (** The fiber whose accumulator holds the registration under [t]. *)
  Definition holder (γ : State) (k : K) (t : nat) : option nat :=
    find (fun n => match fibers Bus γ n with
                   | Some f => existsb (is_uop k t) (acc_of Bus (life Bus f))
                   | None => false
                   end) (names Bus γ).

  (** The reaction a hook triggers: its holder's, if the holder is Active. *)
  Definition deliver (γ : State) (k : K) (h : Tok * nat) : list Label :=
    match holder γ k (fst h) with
    | Some n => match fibers Bus γ n with
                | Some f => if is_active Bus (life Bus f) && negb (disposed Bus f) then [OReact n (snd h)] else []
                | None => []
                end
    | None => []
    end.

  (** Emitting at [k]: one reaction per hook, in the hooks' order. *)
  Definition emit_labels (γ : State) (k : K) : list Label :=
    match binds Bus γ k with
    | Some b => flat_map (deliver γ k) (bst Bus b)
    | None => []
    end.

  Definition EmitStep (γ : State) (k : K) (γ' : State) : Prop := run γ (emit_labels γ k) = Some γ'.
  (** ** E1: the hooks are exactly the live registrations *)

  Local Notation S := (St Bus).
  Local Notation Itm := (K * nat * nat * (S -> S))%type.

  Fixpoint ops_of (l : list (@Undo K Bus)) : list Itm :=
    match l with
    | [] => []
    | UOp _ k p t g :: l' => (k, p, t, g) :: ops_of l'
    | _ :: l' => ops_of l'
    end.

  (** The operation items fiber [x] holds. *)
  Definition opsAt (γ : State) (x : nat) : list Itm :=
    match fibers Bus γ x with Some f => ops_of (acc_of Bus (life Bus f)) | None => [] end.

  Definition otok (e : Itm) : nat := snd (fst e).
  Definition opid (e : Itm) : nat := snd (fst (fst e)).

  Definition TokLt (γ : State) : Prop :=
    forall x e, In e (opsAt γ x) -> otok e < next Bus γ /\ opid e < next Bus γ.
  Definition NoDupTok (γ : State) : Prop := forall x, NoDup (map otok (opsAt γ x)).
  Definition Distinct (γ : State) : Prop :=
    forall x y e e', x <> y -> In e (opsAt γ x) -> In e' (opsAt γ y) -> otok e <> otok e'.

  (** Every item was made by the operation logged under its token. *)
  Definition OpLog (γ : State) : Prop :=
    forall x k p t g, In (k, p, t, g) (opsAt γ x) ->
      exists a, oplog Bus γ t = Some a /\
        exists s s' o, erun nat Nat.eq_dec (rop nat a) t s = Some (s', g, o).

  Definition IsReg (a : ROp nat) (i : nat) : Prop := a = ROn nat i \/ a = RPrepend nat i.

  (** A live registration of handler [i] at [k], provision [p], token [t]. *)
  Definition Reg (γ : State) (k : K) (p t i : nat) : Prop :=
    exists x g a, In (k, p, t, g) (opsAt γ x) /\ oplog Bus γ t = Some a /\ IsReg a i.

  Definition HookExact (γ : State) : Prop :=
    forall k b, binds Bus γ k = Some b ->
      NoDup (map fst (bst Bus b)) /\
      (forall t i, In (t, i) (bst Bus b) -> Reg γ k (pid Bus b) t i) /\
      (forall t i, Reg γ k (pid Bus b) t i -> In (t, i) (bst Bus b)).

  Definition Parts (γ : State) : Prop :=
    TokLt γ /\ NoDupTok γ /\ Distinct γ /\ OpLog γ /\ HookExact γ.

  (** *** Steps that touch no binding, log and item *)
  Definition Frame (γ γ' : State) : Prop :=
    (forall k, binds Bus γ' k = binds Bus γ k) /\
    (forall t, t < next Bus γ -> oplog Bus γ' t = oplog Bus γ t) /\
    next Bus γ <= next Bus γ' /\ (forall x, opsAt γ' x = opsAt γ x).

  Lemma parts_frame (γ γ' : State) : Parts γ -> Frame γ γ' -> Parts γ'.
  Proof.
    intros (Hlt & Hnd & Hd & Hl & He) (Fb & Fo & Fn & Fx).
    assert (Rg : forall k p t i, Reg γ' k p t i <-> Reg γ k p t i).
    { intros k p t i; split; intros (x & g & a & Hin & Ho & Hr).
      - rewrite Fx in Hin; exists x, g, a; split; [exact Hin|split; [|exact Hr]].
        rewrite <- Fo; [exact Ho|exact (proj1 (Hlt x _ Hin))].
      - exists x, g, a; rewrite Fx; split; [exact Hin|split; [|exact Hr]].
        rewrite Fo; [exact Ho|exact (proj1 (Hlt x _ Hin))]. }
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    - intros x e Hin; rewrite Fx in Hin; destruct (Hlt x e Hin); split; lia.
    - intros x; rewrite Fx; apply Hnd.
    - intros x y e e' Hne; rewrite !Fx; apply Hd; exact Hne.
    - intros x k p t g Hin; rewrite Fx in Hin.
      destruct (Hl x k p t g Hin) as (a & Ho & Hrest); exists a; split; [|exact Hrest].
      rewrite Fo; [exact Ho|exact (proj1 (Hlt x _ Hin))].
    - intros k b Hb; rewrite Fb in Hb; destruct (He k b Hb) as (H1 & H2 & H3).
      split; [exact H1|split].
      + intros t i Hin; apply Rg; exact (H2 t i Hin).
      + intros t i Hr; apply H3, Rg; exact Hr.
  Qed.
  (** *** What one bus operation does to the hooks *)
  Lemma mem_false t (s : ESt nat) : mem nat t s = false -> ~ In t (map fst s).
  Proof.
    unfold mem; intros H Hin; apply in_map_iff in Hin as ((t', c) & E & Hin); cbn in E; subst t'.
    assert (existsb (fun h => Nat.eqb (fst h) t) s = true)
      by (apply existsb_exists; exists (t, c); cbn; split; [exact Hin|apply Nat.eqb_refl]).
    rewrite H in H0; discriminate.
  Qed.

  Lemma erun_hooks a t0 s s' g o :
    erun nat Nat.eq_dec (rop nat a) t0 s = Some (s', g, o) ->
    (forall t i, In (t, i) s' <-> In (t, i) s \/ (t = t0 /\ IsReg a i)) /\
    (NoDup (map fst s) -> NoDup (map fst s')).
  Proof.
    intros H; destruct a as [i0|i0]; cbn in H.
    - destruct (mem nat t0 s) eqn:Hm; [discriminate|]; injection H as <- <- <-.
      split.
      + intros t i; rewrite in_app_iff; cbn; unfold IsReg; split.
        * intros [Hin|[[= <- <-]|[]]]; [left; exact Hin|right; split; [reflexivity|left; reflexivity]].
        * intros [Hin|(-> & [[= ->]|E])]; [left; exact Hin|right; left; reflexivity|discriminate].
      + intros Hnd; rewrite map_app; cbn.
        apply NoDup_app; [exact Hnd|constructor; [intros []|constructor]|].
        intros x Hx [<-|[]]; exact (mem_false t0 s Hm Hx).
    - destruct (mem nat t0 s) eqn:Hm; [discriminate|]; injection H as <- <- <-.
      split.
      + intros t i; cbn; unfold IsReg; split.
        * intros [[= <- <-]|Hin]; [right; split; [reflexivity|right; reflexivity]|left; exact Hin].
        * intros [Hin|(-> & [E|[= ->]])]; [right; exact Hin|discriminate|left; reflexivity].
      + intros Hnd; cbn; constructor; [exact (mem_false t0 s Hm)|exact Hnd].
  Qed.

  Lemma erun_inv a t s s' g o :
    erun nat Nat.eq_dec (rop nat a) t s = Some (s', g, o) -> g = remove_tok nat t.
  Proof.
    destruct a; cbn; intros H; destruct (mem nat t s); try discriminate; injection H as _ <- _; reflexivity.
  Qed.

  (** *** An operation *)
  Lemma parts_op (γ γ' : State) x k b a s' g o :
    Parts γ -> binds Bus γ k = Some b -> pid Bus b < next Bus γ ->
    erun nat Nat.eq_dec (rop nat a) (next Bus γ) (bst Bus b) = Some (s', g, o) ->
    (forall k', binds Bus γ' k' =
       if keqb k' k then Some (mkBinding Bus (pid Bus b) (owner Bus b) s') else binds Bus γ k') ->
    oplog Bus γ' (next Bus γ) = Some a ->
    (forall t, t < next Bus γ -> oplog Bus γ' t = oplog Bus γ t) ->
    next Bus γ < next Bus γ' ->
    opsAt γ' x = (k, pid Bus b, next Bus γ, g) :: opsAt γ x ->
    (forall y, y <> x -> opsAt γ' y = opsAt γ y) ->
    Parts γ'.
  Proof.
    intros (Hlt & Hnd & Hd & Hl & He) Hb Hpb Hrun Fb Fo0 Fo Fn Fx Fy.
    assert (Hat : forall y e, In e (opsAt γ' y) -> In e (opsAt γ y) \/ (y = x /\ e = (k, pid Bus b, next Bus γ, g))).
    { intros y e Hin; destruct (Nat.eq_dec y x) as [->|Hne].
      - rewrite Fx in Hin; destruct Hin as [<-|Hin]; [right; auto|left; exact Hin].
      - rewrite (Fy y Hne) in Hin; left; exact Hin. }
    assert (Hold : forall y e, In e (opsAt γ y) -> In e (opsAt γ' y)).
    { intros y e Hin; destruct (Nat.eq_dec y x) as [->|Hne]; [rewrite Fx; right; exact Hin|rewrite (Fy y Hne); exact Hin]. }
    assert (Rg : forall k' p t i, Reg γ' k' p t i <->
                  Reg γ k' p t i \/ (k' = k /\ p = pid Bus b /\ t = next Bus γ /\ IsReg a i)).
    { intros k' p t i; split.
      - intros (y & g' & a' & Hin & Ho & Hr).
        destruct (Hat y _ Hin) as [Hin0|(-> & E)].
        + left; exists y, g', a'; split; [exact Hin0|split; [|exact Hr]].
          rewrite <- Fo; [exact Ho|exact (proj1 (Hlt y _ Hin0))].
        + injection E as -> -> -> ->; right; rewrite Fo0 in Ho; injection Ho as <-; auto.
      - intros [(y & g' & a' & Hin & Ho & Hr)|(-> & -> & -> & Hr)].
        + exists y, g', a'; split; [exact (Hold y _ Hin)|split; [|exact Hr]].
          rewrite Fo; [exact Ho|exact (proj1 (Hlt y _ Hin))].
        + exists x, g, a; rewrite Fx; split; [left; reflexivity|split; [exact Fo0|exact Hr]]. }
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    - intros y e Hin; destruct (Hat y e Hin) as [Hin0|(_ & ->)]; [destruct (Hlt y e Hin0); split; lia|].
      cbn; split; lia.
    - intros y; destruct (Nat.eq_dec y x) as [->|Hne]; [|rewrite (Fy y Hne); apply Hnd].
      rewrite Fx; cbn; constructor; [|apply Hnd].
      intros Hin; apply in_map_iff in Hin as (e & E & Hin); destruct (Hlt x e Hin); lia.
    - intros y y' e e' Hne Hin Hin'.
      destruct (Hat y e Hin) as [Hin0|(-> & ->)], (Hat y' e' Hin') as [Hin0'|(-> & ->)];
        [exact (Hd y y' e e' Hne Hin0 Hin0')| | |contradiction].
      + destruct (Hlt y e Hin0); cbn; lia.
      + destruct (Hlt y' e' Hin0'); cbn; lia.
    - intros y k' p t g' Hin.
      destruct (Hat y _ Hin) as [Hin0|(-> & E)].
      + destruct (Hl y k' p t g' Hin0) as (a' & Ho & Hrest); exists a'; split; [|exact Hrest].
        rewrite Fo; [exact Ho|exact (proj1 (Hlt y _ Hin0))].
      + injection E as -> -> -> ->; exists a; split; [exact Fo0|eauto].
    - intros k' b' Hb'; rewrite Fb in Hb'.
      destruct (keqb k' k) eqn:Ek.
      + unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
        injection Hb' as <-; cbn [pid bst].
        destruct (He k b Hb) as (H1 & H2 & H3).
        destruct (erun_hooks a (next Bus γ) (bst Bus b) s' g o Hrun) as (Hs & Hnd').
        split; [exact (Hnd' H1)|split].
        * intros t i Hin; apply Rg; apply Hs in Hin as [Hin|(-> & Hr)]; [left; exact (H2 t i Hin)|].
          right; auto.
        * intros t i Hr; apply Hs; apply Rg in Hr as [Hr|(_ & _ & -> & Hr)]; [left; exact (H3 t i Hr)|].
          right; auto.
      + destruct (He k' b' Hb') as (H1 & H2 & H3); split; [exact H1|split].
        * intros t i Hin; apply Rg; left; exact (H2 t i Hin).
        * intros t i Hr; apply H3; apply Rg in Hr as [Hr|(E & _)]; [exact Hr|].
          subst k'; unfold keqb in Ek; destruct (K_eq_dec k k); [discriminate|contradiction].
  Qed.
  (** *** A provide *)
  Lemma parts_prov (γ γ' : State) k x' :
    Parts γ -> binds Bus γ k = None ->
    (forall k', binds Bus γ' k' =
       if keqb k' k then Some (mkBinding Bus (next Bus γ) x' []) else binds Bus γ k') ->
    (forall t, t < next Bus γ -> oplog Bus γ' t = oplog Bus γ t) ->
    next Bus γ < next Bus γ' -> (forall x, opsAt γ' x = opsAt γ x) ->
    Parts γ'.
  Proof.
    intros P Hb Fb Fo Fn Fx.
    assert (Rg : forall k' p t i, Reg γ' k' p t i <-> Reg γ k' p t i).
    { destruct P as (Hlt & _); intros k' p t i; split; intros (x & g & a & Hin & Ho & Hr).
      - rewrite Fx in Hin; exists x, g, a; split; [exact Hin|split; [|exact Hr]].
        rewrite <- Fo; [exact Ho|exact (proj1 (Hlt x _ Hin))].
      - exists x, g, a; rewrite Fx; split; [exact Hin|split; [|exact Hr]].
        rewrite Fo; [exact Ho|exact (proj1 (Hlt x _ Hin))]. }
    set (γm := mkState Bus (next Bus γ') (fibers Bus γ') (binds Bus γ) (oplog Bus γ') (inilog Bus γ')).
    assert (Pm : Parts γm).
    { apply (parts_frame γ γm P); refine (conj _ (conj _ (conj _ _))).
      - intros k'; reflexivity.
      - intros t Ht; exact (Fo t Ht).
      - cbn; lia.
      - intros x; exact (Fx x). }
    destruct P as (Hlt & _ & _ & _ & He).
    destruct Pm as (Hlt' & Hnd' & Hd' & Hl' & _).
    refine (conj _ (conj _ (conj _ (conj _ _)))); [exact Hlt'|exact Hnd'|exact Hd'|exact Hl'|].
    intros k' b' Hb'; rewrite Fb in Hb'.
    destruct (keqb k' k) eqn:Ek.
    - injection Hb' as <-; cbn [pid bst]; split; [constructor|split; [intros t i []|]].
      intros t i Hr; apply Rg in Hr as (y & g & a & Hin & _).
      destruct (Hlt y _ Hin) as (_ & Hp); cbn in Hp; lia.
    - destruct (He k' b' Hb') as (H1 & H2 & H3); split; [exact H1|split].
      + intros t i Hin; apply Rg; exact (H2 t i Hin).
      + intros t i Hr; apply H3, Rg; exact Hr.
  Qed.

  Lemma remove_tok_in t0 (s : ESt nat) t i : In (t, i) (remove_tok nat t0 s) <-> In (t, i) s /\ t <> t0.
  Proof.
    unfold remove_tok; rewrite filter_In; cbn.
    destruct (Nat.eqb_spec t t0); cbn; split; intros [H1 H2]; auto; try discriminate; contradiction.
  Qed.

  Lemma remove_tok_nodup t0 (s : ESt nat) : NoDup (map fst s) -> NoDup (map fst (remove_tok nat t0 s)).
  Proof.
    induction s as [|[t i] s IH]; cbn; intros Hnd; [constructor|].
    inversion Hnd as [|? ? Hni Hnd']; subst.
    destruct (negb (Nat.eqb t t0)); cbn; [|exact (IH Hnd')].
    constructor; [|exact (IH Hnd')].
    intros Hin; apply Hni; apply in_map_iff in Hin as ((t', i') & E & Hin); cbn in E; subst t'.
    apply (in_map fst _ (t, i')); unfold remove_tok in Hin; apply filter_In in Hin; exact (proj1 Hin).
  Qed.

  (** *** Undoing an operation *)
  Lemma parts_undo_op (γ γ' : State) x k p t0 g :
    Parts γ ->
    opsAt γ x = (k, p, t0, g) :: opsAt γ' x -> (forall y, y <> x -> opsAt γ' y = opsAt γ y) ->
    (forall t, t < next Bus γ -> oplog Bus γ' t = oplog Bus γ t) -> next Bus γ <= next Bus γ' ->
    (forall k', k' <> k -> binds Bus γ' k' = binds Bus γ k') ->
    ((forall b, binds Bus γ k = Some b -> pid Bus b <> p) /\ binds Bus γ' k = binds Bus γ k \/
     exists b, binds Bus γ k = Some b /\ pid Bus b = p /\
       binds Bus γ' k = Some (mkBinding Bus p (owner Bus b) (g (bst Bus b)))) ->
    Parts γ'.
  Proof.
    intros (Hlt & Hnd & Hd & Hl & He) Fx Fy Fo Fn Fbo Fbk.
    assert (Hsub : forall y e, In e (opsAt γ' y) -> In e (opsAt γ y)).
    { intros y e Hin; destruct (Nat.eq_dec y x) as [->|Hne]; [rewrite Fx; right; exact Hin|rewrite <- (Fy y Hne); exact Hin]. }
    assert (Hhead : In (k, p, t0, g) (opsAt γ x)) by (rewrite Fx; left; reflexivity).
    (* the popped token is held nowhere else *)
    assert (Hgone : forall y e, In e (opsAt γ' y) -> otok e <> t0).
    { intros y e Hin E; destruct (Nat.eq_dec y x) as [->|Hne].
      - specialize (Hnd x); rewrite Fx in Hnd; cbn in Hnd; inversion Hnd as [|? ? Hni].
        apply Hni; rewrite <- E; apply in_map; exact Hin.
      - exact (Hd y x e _ Hne (Hsub y e Hin) Hhead E). }
    (* same token, same item *)
    assert (Huniq : forall y e, In e (opsAt γ y) -> otok e = t0 -> y = x /\ e = (k, p, t0, g)).
    { intros y e Hin E; destruct (Nat.eq_dec y x) as [->|Hne]; [|exfalso; exact (Hd y x e _ Hne Hin Hhead E)].
      split; [reflexivity|]; rewrite Fx in Hin; destruct Hin as [<-|Hin]; [reflexivity|].
      exfalso; exact (Hgone x e Hin E). }
    assert (Rg : forall k' p' t i, Reg γ' k' p' t i <-> Reg γ k' p' t i /\ t <> t0).
    { intros k' p' t i; split.
      - intros (y & g' & a & Hin & Ho & Hr); split; [|exact (Hgone y _ Hin)].
        exists y, g', a; split; [exact (Hsub y _ Hin)|split; [|exact Hr]].
        rewrite <- Fo; [exact Ho|exact (proj1 (Hlt y _ (Hsub y _ Hin)))].
      - intros ((y & g' & a & Hin & Ho & Hr) & Ht).
        exists y, g', a; split.
        + destruct (Nat.eq_dec y x) as [->|Hne]; [|rewrite (Fy y Hne); exact Hin].
          rewrite Fx in Hin; destruct Hin as [E|Hin]; [apply (f_equal otok) in E; cbn in E; congruence|exact Hin].
        + split; [|exact Hr]; rewrite Fo; [exact Ho|exact (proj1 (Hlt y _ Hin))]. }
    (* a hook under the popped token is the popped registration *)
    assert (Hhk : forall k' b i, binds Bus γ k' = Some b -> In (t0, i) (bst Bus b) ->
                    k' = k /\ pid Bus b = p /\ exists a, oplog Bus γ t0 = Some a /\ IsReg a i).
    { intros k' b i Hb Hin; destruct (He k' b Hb) as (_ & H2 & _).
      destruct (H2 t0 i Hin) as (y & g' & a & Hy & Ho & Hr).
      destruct (Huniq y _ Hy eq_refl) as (_ & E); injection E as -> -> _.
      split; [reflexivity|split; [reflexivity|eauto]]. }
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    - intros y e Hin; destruct (Hlt y e (Hsub y e Hin)); split; lia.
    - intros y; destruct (Nat.eq_dec y x) as [->|Hne]; [|rewrite (Fy y Hne); apply Hnd].
      specialize (Hnd x); rewrite Fx in Hnd; cbn in Hnd; inversion Hnd; assumption.
    - intros y y' e e' Hne Hin Hin'; exact (Hd y y' e e' Hne (Hsub y e Hin) (Hsub y' e' Hin')).
    - intros y k' p' t g' Hin; destruct (Hl y k' p' t g' (Hsub y _ Hin)) as (a & Ho & Hrest).
      exists a; split; [|exact Hrest]; rewrite Fo; [exact Ho|exact (proj1 (Hlt y _ (Hsub y _ Hin)))].
    - (* unchanged bindings keep their hooks; none is under the popped token *)
      assert (Keep : forall k' b, binds Bus γ' k' = Some b -> binds Bus γ k' = Some b ->
                       (k' = k -> pid Bus b <> p) ->
                       NoDup (map fst (bst Bus b)) /\
                       (forall t i, In (t, i) (bst Bus b) -> Reg γ' k' (pid Bus b) t i) /\
                       (forall t i, Reg γ' k' (pid Bus b) t i -> In (t, i) (bst Bus b))).
      { intros k' b _ Hb Hp; destruct (He k' b Hb) as (H1 & H2 & H3); split; [exact H1|split].
        - intros t i Hin; apply Rg; split; [exact (H2 t i Hin)|intros ->].
          destruct (Hhk k' b i Hb Hin) as (-> & Hpb & _); exact (Hp eq_refl Hpb).
        - intros t i Hr; apply Rg in Hr as (Hr & _); exact (H3 t i Hr). }
      intros k' b' Hb'.
      destruct (K_eq_dec k' k) as [->|Hne]; [|apply (Keep k' b' Hb'); [rewrite <- (Fbo k' Hne); exact Hb'|intros E; contradiction]].
      destruct Fbk as [(Hnp & Ek)|(b & Hb & Hpb & Ek)].
      + apply (Keep k b' Hb'); [rewrite <- Ek; exact Hb'|intros _; exact (Hnp b' ltac:(rewrite <- Ek; exact Hb'))].
      + rewrite Ek in Hb'; injection Hb' as <-; cbn [pid bst].
        destruct (He k b Hb) as (H1 & H2 & H3); rewrite Hpb in H2, H3.
        destruct (Hl x k p t0 g Hhead) as (a & Ho & s0 & s1 & o & Hrun).
        pose proof (erun_inv a t0 s0 s1 g o Hrun); subst g.
        split; [exact (remove_tok_nodup t0 _ H1)|split].
        * intros t i Hin; apply remove_tok_in in Hin as (Hin & Ht); apply Rg; split; [exact (H2 t i Hin)|exact Ht].
        * intros t i Hr; apply Rg in Hr as (Hr & Ht); apply remove_tok_in; split; [exact (H3 t i Hr)|exact Ht].
  Qed.

  (** *** Undoing a provide *)
  Lemma parts_undo_prov (γ γ' : State) k :
    Parts γ -> (forall t, t < next Bus γ -> oplog Bus γ' t = oplog Bus γ t) -> next Bus γ <= next Bus γ' ->
    (forall x, opsAt γ' x = opsAt γ x) ->
    (forall k', k' <> k -> binds Bus γ' k' = binds Bus γ k') -> binds Bus γ' k = None ->
    Parts γ'.
  Proof.
    intros P Fo Fn Fx Fbo Fbk.
    set (γm := mkState Bus (next Bus γ') (fibers Bus γ') (binds Bus γ) (oplog Bus γ') (inilog Bus γ')).
    assert (Pm : Parts γm).
    { apply (parts_frame γ γm P); refine (conj _ (conj _ (conj _ _))).
      - intros k'; reflexivity.
      - intros t Ht; exact (Fo t Ht).
      - cbn; lia.
      - intros x; exact (Fx x). }
    destruct Pm as (Hlt & Hnd & Hd & Hl & He).
    refine (conj _ (conj _ (conj _ (conj _ _)))); [exact Hlt|exact Hnd|exact Hd|exact Hl|].
    intros k' b' Hb'; destruct (K_eq_dec k' k) as [->|Hne]; [congruence|].
    rewrite (Fbo k' Hne) in Hb'; exact (He k' b' Hb').
  Qed.
  (** *** Every step is one of the cases above *)
  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.

  Lemma ops_set_life (γ : State) n f l y :
    opsAt (set_life Bus γ n f l) y = if Nat.eqb y n then ops_of (acc_of Bus l) else opsAt γ y.
  Proof. unfold opsAt; rewrite fibers_set_life; destruct (Nat.eqb y n); reflexivity. Qed.

  Section Step.
    Hypothesis HEmpty : forall c k s P, Sub Bus (@PProvide K Bus C k s P) (body Bus (prog c)) -> s = [].

    Lemma parts_step (γ γ' : State) ℓ :
      WF γ -> Prov Bus prog γ -> Parts γ -> step γ ℓ = Some γ' -> Parts γ'.
    Proof.
      intros W PV P H; destruct ℓ; crush H.
      all: try (apply (parts_frame γ _ P); refine (conj _ (conj _ (conj _ _)));
                [ intros k'; reflexivity | intros t _; reflexivity | cbn; lia | intros y ];
                first
                  [ rewrite ops_set_life;
                    match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b) as [<-|_] end;
                    [|reflexivity];
                    unfold opsAt;
                    match goal with E : fibers Bus _ ?m = Some ?h |- context [fibers Bus _ ?m] => rewrite E end;
                    match goal with E : life Bus ?h = _ |- context [life Bus ?h] => rewrite E end; reflexivity
                  | idtac ]; fail).
      all: assert (Hnx : fibers Bus γ (next Bus γ) = None)
        by (destruct (fibers Bus γ (next Bus γ)) as [fx|] eqn:E; [pose proof (wf_names _ _ _ _ W _ fx E); lia|reflexivity]).
      all: try (apply (parts_frame γ _ P); refine (conj _ (conj _ (conj _ _)));
                [ intros k'; reflexivity | intros t _; reflexivity | cbn; lia | intros y ];
                unfold opsAt; cbn; unfold fupd;
                repeat match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b) end;
                subst; cbn; try reflexivity;
                try (rewrite Hnx; reflexivity);
                match goal with E : fibers Bus _ ?m = Some ?h |- context [fibers Bus _ ?m] => rewrite E end; cbn;
                try (match goal with E : life Bus ?h = _ |- context [life Bus ?h] => rewrite E end); cbn;
                reflexivity; fail).
      - (* an operation *)
        apply Nat.eqb_eq in Heqb0; subst n0.
        pose proof (proj1 (pv_fib _ _ _ PV n f Heqo) _ _ _ Heql) as Hsub.
        apply (parts_op γ _ n k b a s s0 o P Heqo1 (wf_pids _ _ _ _ W k b Heqo1) Heqo2).
        + intros k'; reflexivity.
        + cbn; rewrite Nat.eqb_refl; reflexivity.
        + intros t Ht; cbn; destruct (Nat.eqb_spec t (next Bus γ)); [lia|reflexivity].
        + cbn; lia.
        + rewrite ops_set_life, Nat.eqb_refl; cbn; unfold opsAt; rewrite Heqo, Heql; reflexivity.
        + intros y Hy; rewrite ops_set_life; destruct (Nat.eqb_spec y n); [contradiction|reflexivity].
      - (* a provide *)
        pose proof (proj1 (pv_fib _ _ _ PV n f Heqo) _ _ _ Heql) as Hsub.
        pose proof (HEmpty _ _ _ _ Hsub); subst s.
        apply (parts_prov γ _ k n P).
        + match goal with E : binds Bus γ k = None |- _ => exact E end.
        + intros k'; reflexivity.
        + intros t _; reflexivity.
        + cbn; lia.
        + intros y; rewrite ops_set_life; destruct (Nat.eqb_spec y n) as [->|]; [|reflexivity].
          cbn; unfold opsAt; rewrite Heqo, Heql; reflexivity.
      - (* undoing an operation on its binding *)
        apply (parts_undo_op γ _ n k pid tok g P).
        + rewrite ops_set_life, Nat.eqb_refl; unfold opsAt; rewrite Heqo, Heql; reflexivity.
        + intros y Hy; rewrite ops_set_life; destruct (Nat.eqb_spec y n); [contradiction|reflexivity].
        + intros t _; reflexivity.
        + cbn; lia.
        + intros k' Hk'; cbn; unfold bupd, keqb; destruct (K_eq_dec k' k); [contradiction|reflexivity].
        + right; apply Nat.eqb_eq in Heqb0; exists b; split; [exact Heqo0|split; [exact Heqb0|]].
          cbn; unfold bupd, keqb; destruct (K_eq_dec k k); [|contradiction]; rewrite Heqb0; reflexivity.
      - (* undoing an operation on a binding since replaced *)
        apply (parts_undo_op γ _ n k pid tok g P).
        + rewrite ops_set_life, Nat.eqb_refl; unfold opsAt; rewrite Heqo, Heql; reflexivity.
        + intros y Hy; rewrite ops_set_life; destruct (Nat.eqb_spec y n); [contradiction|reflexivity].
        + intros t _; reflexivity.
        + cbn; lia.
        + intros k' _; reflexivity.
        + left; split; [|reflexivity].
          intros b' E; rewrite Heqo0 in E; injection E as <-; apply Nat.eqb_neq; exact Heqb0.
      - (* undoing an operation on a binding since withdrawn *)
        apply (parts_undo_op γ _ n k pid tok g P).
        + rewrite ops_set_life, Nat.eqb_refl; unfold opsAt; rewrite Heqo, Heql; reflexivity.
        + intros y Hy; rewrite ops_set_life; destruct (Nat.eqb_spec y n); [contradiction|reflexivity].
        + intros t _; reflexivity.
        + cbn; lia.
        + intros k' _; reflexivity.
        + left; split; [|reflexivity]; intros b' E; congruence.
      - (* undoing a provide *)
        apply (parts_undo_prov γ _ k P).
        + intros t _; reflexivity.
        + cbn; lia.
        + intros y; rewrite ops_set_life; destruct (Nat.eqb_spec y n) as [->|]; [|reflexivity].
          unfold opsAt; rewrite Heqo, Heql; reflexivity.
        + intros k' Hk'; cbn; unfold bupd, keqb; destruct (K_eq_dec k' k); [contradiction|reflexivity].
        + cbn; unfold bupd, keqb; destruct (K_eq_dec k k); [reflexivity|contradiction].
    Qed.

    (** The invariant, from the initial state along any run. *)
    Definition EInv (γ : State) : Prop := WF γ /\ Prov Bus prog γ /\ Parts γ.

    Lemma einv_init : EInv (@init K Bus C).
    Proof.
      split; [exact (wf_init K_eq_dec Bus prog)|split; [exact (prov_init Bus prog)|]].
      refine (conj _ (conj _ (conj _ (conj _ _)))).
      - intros x e [].
      - intros x; constructor.
      - intros x y e e' _ [].
      - intros x k p t g [].
      - intros k b Hb; discriminate.
    Qed.

    Lemma einv_step (γ γ' : State) ℓ : EInv γ -> step γ ℓ = Some γ' -> EInv γ'.
    Proof.
      intros (W & PV & P) H; split; [exact (preservation _ _ _ _ _ _ W H)|split].
      - exact (prov_step _ _ _ _ _ _ W PV H).
      - exact (parts_step γ γ' ℓ W PV P H).
    Qed.

    Lemma einv_run (γ γ' : State) ls : EInv γ -> run γ ls = Some γ' -> EInv γ'.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ I H; [congruence|].
      destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      exact (IH γ1 (einv_step γ γ1 ℓ I Hs) H).
    Qed.

    (** E1: in every reachable state, each event key's hooks are exactly
        its live registrations, each once, under the provision it is
        bound to now. *)
    Theorem hook_exact ls (γ : State) : run (@init K Bus C) ls = Some γ -> HookExact γ.
    Proof. intros H; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (einv_run _ _ ls einv_init H))))))). Qed.

    (** A registration is held by one fiber only. *)
    Theorem reg_holder_unique ls (γ : State) x y k k' p p' t g g' :
      run (@init K Bus C) ls = Some γ ->
      In (k, p, t, g) (opsAt γ x) -> In (k', p', t, g') (opsAt γ y) -> x = y.
    Proof.
      intros H Hx Hy; destruct (einv_run _ _ ls einv_init H) as (_ & _ & _ & _ & Hd & _).
      destruct (Nat.eq_dec x y) as [|Hne]; [assumption|].
      exfalso; exact (Hd x y _ _ Hne Hx Hy eq_refl).
    Qed.
  End Step.
  (** ** E2: each live registration of an Active fiber, exactly once *)

  Lemma ops_of_in l k p t g : In (k, p, t, g) (ops_of l) <-> In (UOp Bus k p t g) l.
  Proof.
    induction l as [|u l IH]; cbn; [tauto|].
    destruct u as [k' p' t' g'|k' p'|m]; cbn; rewrite IH; split.
    - intros [E|H]; [left; injection E as -> -> -> ->; reflexivity|right; exact H].
    - intros [E|H]; [left; injection E as -> -> -> ->; reflexivity|right; exact H].
    - intros H; right; exact H.
    - intros [E|H]; [discriminate|exact H].
    - intros H; right; exact H.
    - intros [E|H]; [discriminate|exact H].
  Qed.

  Lemma is_uop_true k t u : is_uop k t u = true <-> exists p g, u = UOp Bus k p t g.
  Proof.
    destruct u as [k' p g|k' p|m]; cbn; split; try discriminate; try (intros (? & ? & E); discriminate).
    - unfold keqb; destruct (K_eq_dec k' k) as [->|]; [|discriminate]; cbn.
      intros E; apply Nat.eqb_eq in E as ->; eauto.
    - intros (p' & g' & E); injection E as -> _ -> _; unfold keqb.
      destruct (K_eq_dec k k); [|contradiction]; apply Nat.eqb_refl.
  Qed.

  Lemma holds_iff (γ : State) n k t :
    match fibers Bus γ n with
    | Some f => existsb (is_uop k t) (acc_of Bus (life Bus f))
    | None => false
    end = true <-> exists p g, In (k, p, t, g) (opsAt γ n).
  Proof.
    unfold opsAt; destruct (fibers Bus γ n) as [f|]; [|split; [discriminate|intros (? & ? & [])]].
    rewrite existsb_exists; split.
    - intros (u & Hin & Hu); apply is_uop_true in Hu as (p & g & ->); exists p, g; apply ops_of_in; exact Hin.
    - intros (p & g & Hin); exists (UOp Bus k p t g); split; [apply ops_of_in; exact Hin|].
      apply is_uop_true; eauto.
  Qed.

  Lemma holder_some (γ : State) k t n : holder γ k t = Some n -> exists p g, In (k, p, t, g) (opsAt γ n).
  Proof. unfold holder; intros H; apply find_some in H as (_ & H); apply holds_iff; exact H. Qed.

  Lemma holder_exists (γ : State) k p t g n : WF γ -> In (k, p, t, g) (opsAt γ n) ->
    exists n', holder γ k t = Some n'.
  Proof.
    intros W Hin.
    assert (Hn : In n (names Bus γ)).
    { unfold opsAt in Hin; destruct (fibers Bus γ n) as [f|] eqn:Hf; [|destruct Hin].
      unfold names; apply in_seq; pose proof (wf_names _ _ _ _ W n f Hf); lia. }
    unfold holder; destruct (find _ (names Bus γ)) as [n'|] eqn:E; [eauto|].
    exfalso; pose proof (find_none _ _ E n Hn) as H; cbv beta in H.
    assert (H' : exists p g, In (k, p, t, g) (opsAt γ n)) by eauto.
    apply holds_iff in H'; congruence.
  Qed.

  Definition Active (γ : State) (n : nat) : Prop :=
    exists f, fibers Bus γ n = Some f /\ is_active Bus (life Bus f) = true /\ disposed Bus f = false.

  (** A live registration of handler [i] by fiber [n]. *)
  Definition RegBy (γ : State) (k : K) (p t i n : nat) : Prop :=
    exists g a, In (k, p, t, g) (opsAt γ n) /\ oplog Bus γ t = Some a /\ IsReg a i.
  Definition target_of (γ : State) (k : K) (h : Tok * nat) : list (nat * nat * nat) :=
    match holder γ k (fst h) with
    | Some n => match fibers Bus γ n with
                | Some f => if is_active Bus (life Bus f) && negb (disposed Bus f) then [(fst h, n, snd h)] else []
                | None => []
                end
    | None => []
    end.

  Lemma emit_as_targets (γ : State) k hs :
    flat_map (deliver γ k) hs = map (fun e => OReact (snd (fst e)) (snd e)) (flat_map (target_of γ k) hs).
  Proof.
    induction hs as [|h hs IH]; cbn; [reflexivity|]; rewrite map_app, IH; f_equal.
    unfold deliver, target_of; destruct (holder γ k (fst h)) as [n|]; [|reflexivity].
    destruct (fibers Bus γ n) as [f|]; [|reflexivity]; destruct (is_active Bus (life Bus f) && negb (disposed Bus f)); reflexivity.
  Qed.

  Lemma targets_nodup (γ : State) k (hs : list (Tok * nat)) :
    NoDup (map fst hs) -> NoDup (map (fun e => fst (fst e)) (flat_map (target_of γ k) hs)).
  Proof.
    induction hs as [|h hs IH]; cbn; intros Hnd; [constructor|].
    inversion Hnd as [|? ? Hni Hnd']; subst.
    assert (Hfst : forall e, In e (flat_map (target_of γ k) hs) -> In (fst (fst e)) (map fst hs)).
    { intros e He; apply in_flat_map in He as (h' & Hh' & He); unfold target_of in He.
      destruct (holder γ k (fst h')); [|destruct He].
      destruct (fibers Bus γ n); [|destruct He]; destruct (is_active Bus (life Bus f) && negb (disposed Bus f)); [|destruct He].
      destruct He as [<-|[]]; cbn; apply in_map; exact Hh'. }
    unfold target_of at 1; destruct (holder γ k (fst h)) as [n|]; [|exact (IH Hnd')].
    destruct (fibers Bus γ n) as [f|]; [|exact (IH Hnd')]; destruct (is_active Bus (life Bus f) && negb (disposed Bus f)); [|exact (IH Hnd')].
    cbn; constructor; [|exact (IH Hnd')].
    intros Hin; apply in_map_iff in Hin as (e & E & He); apply Hni; rewrite <- E; exact (Hfst e He).
  Qed.

  (** E2. An emit at [k] triggers one reaction per live registration of
      an Active fiber, in the hooks' order: the list [L] of (token, fiber,
      handler) has no token twice, and holds exactly those registrations.
      In particular no reaction goes to a fiber that is not Active. *)
  Theorem emit_exact (γ : State) k b :
    EInv γ -> binds Bus γ k = Some b ->
    exists L : list (nat * nat * nat),
      emit_labels γ k = map (fun e => OReact (snd (fst e)) (snd e)) L /\
      NoDup (map (fun e => fst (fst e)) L) /\
      forall t n i, In (t, n, i) L <-> RegBy γ k (pid Bus b) t i n /\ Active γ n.
  Proof.
    intros (W & _ & _ & _ & Hd & _ & He) Hb.
    destruct (He k b Hb) as (H1 & H2 & H3).
    assert (Same : forall x y t p p' g g', In (k, p, t, g) (opsAt γ x) -> In (k, p', t, g') (opsAt γ y) -> x = y).
    { intros x y t p p' g g' Hx Hy; destruct (Nat.eq_dec x y) as [|Hne]; [assumption|].
      exfalso; exact (Hd x y _ _ Hne Hx Hy eq_refl). }
    exists (flat_map (target_of γ k) (bst Bus b)); split; [unfold emit_labels; rewrite Hb; apply emit_as_targets|].
    split; [exact (targets_nodup γ k _ H1)|].
    intros t n i; rewrite in_flat_map; split.
    - intros ((t', i') & Hh & He'); unfold target_of in He'; cbn in He'.
      destruct (holder γ k t') as [n'|] eqn:Eh; [|destruct He'].
      destruct (fibers Bus γ n') as [f|] eqn:Ef; [|destruct He'].
      destruct (is_active Bus (life Bus f) && negb (disposed Bus f)) eqn:Ea; [|destruct He'].
      apply andb_true_iff in Ea as [Ea Ed]; apply negb_true_iff in Ed.
      destruct He' as [E|[]]; injection E as <- <- <-.
      destruct (H2 t' i' Hh) as (x & g & a & Hx & Ho & Hr).
      destruct (holder_some γ k t' n' Eh) as (p' & g' & Hn').
      rewrite (Same x n' t' _ _ _ _ Hx Hn') in Hx.
      split; [exists g, a; auto|exists f; auto].
    - intros ((g & a & Hn & Ho & Hr) & (f & Ef & Ea & Ed)).
      assert (Hh : In (t, i) (bst Bus b)) by (apply H3; exists n, g, a; auto).
      exists (t, i); split; [exact Hh|].
      destruct (holder_exists γ k _ t g n W Hn) as (n' & Eh).
      destruct (holder_some γ k t n' Eh) as (p' & g' & Hn').
      rewrite <- (Same n n' t _ _ _ _ Hn Hn') in Eh.
      unfold target_of; cbn; rewrite Eh, Ef, Ea, Ed; left; reflexivity.
  Qed.

  Corollary emit_only_active (γ : State) k n i :
    EInv γ -> In (OReact n i) (emit_labels γ k) -> Active γ n.
  Proof.
    intros I Hin; destruct (binds Bus γ k) as [b|] eqn:Hb; [|unfold emit_labels in Hin; rewrite Hb in Hin; destruct Hin].
    destruct (emit_exact γ k b I Hb) as (L & E & _ & HL).
    rewrite E in Hin; apply in_map_iff in Hin as (((t, n'), i') & Eq & Hin); cbn in Eq.
    injection Eq as -> ->; exact (proj2 (proj1 (HL t n i) Hin)).
  Qed.
  (** ** Where an operation item comes from

      Every operation item on a fiber's accumulator was made by an
      operation of that fiber's component body, and the log records which
      ([OpSrc]). It holds initially and every step keeps it
      ([osrc_step]): an item is drawn by [L-Step] from the program being
      loaded, a residual of the body ([Recovery.Prov]), the log entry of
      its token is written then and never again, and no step changes a
      fiber's component. *)
  Definition OpSrc (γ : State) : Prop :=
    forall x f k p t g, fibers Bus γ x = Some f -> In (UOp Bus k p t g) (acc_of Bus (life Bus f)) ->
      exists a, oplog Bus γ t = Some a /\ Recovery.OpIn Bus a (body Bus (prog (comp Bus f))).

  Lemma osrc_init : OpSrc (@init K Bus C).
  Proof. intros x f k p t g Hx; discriminate. Qed.

  Local Ltac ocrush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.

  Lemma oplog_step (γ γ' : State) ℓ t : step γ ℓ = Some γ' -> t < next Bus γ -> oplog Bus γ' t = oplog Bus γ t.
  Proof.
    intros H Ht; destruct ℓ; ocrush H; cbn; try reflexivity.
    all: destruct (Nat.eqb_spec t (next Bus γ)); [lia|reflexivity].
  Qed.

  Lemma fresh_acc (γ γ' : State) ℓ f' :
    WF γ -> step γ ℓ = Some γ' -> fibers Bus γ' (next Bus γ) = Some f' -> acc_of Bus (life Bus f') = [].
  Proof.
    intros W H Hx.
    assert (Hnx : fibers Bus γ (next Bus γ) = None)
      by (destruct (fibers Bus γ (next Bus γ)) as [fx|] eqn:E; [pose proof (wf_names _ _ _ _ W _ fx E); lia|reflexivity]).
    destruct ℓ; ocrush H; cbn in Hx; unfold fupd in Hx;
      repeat match type of Hx with context [Nat.eqb ?a ?b] =>
        let E := fresh "E" in destruct (Nat.eqb_spec a b) as [E|E] end;
      subst; try congruence; injection Hx as <-; reflexivity.
  Qed.

  (** The item a step draws under the token [next γ] is an operation of
      the body, logged under that token. *)
  Lemma new_op_item (γ γ' : State) ℓ x f' k p g :
    Prov Bus prog γ -> step γ ℓ = Some γ' -> fibers Bus γ' x = Some f' -> x <> next Bus γ ->
    In (UOp Bus k p (next Bus γ) g) (acc_of Bus (life Bus f')) ->
    exists a, oplog Bus γ' (next Bus γ) = Some a /\ Recovery.OpIn Bus a (body Bus (prog (comp Bus f'))).
  Proof.
    intros PV H Hx Hne Hin.
    assert (Old : forall y f, fibers Bus γ y = Some f -> ~ In (UOp Bus k p (next Bus γ) g) (acc_of Bus (life Bus f))).
    { intros y f Hf I; destruct (proj2 (pv_fib _ _ _ PV y f Hf) k p (next Bus γ) g I) as (_ & Ht & _); lia. }
    destruct ℓ; ocrush H; cbn in Hx; unfold fupd in Hx;
      repeat match type of Hx with context [Nat.eqb ?a ?b] =>
        let E := fresh "E" in destruct (Nat.eqb_spec a b) as [E|E] end;
      subst; try congruence;
      try (exfalso; exact (Old _ _ Hx Hin));
      injection Hx as <-; cbn in Hin.
    all: try (exfalso;
      match goal with |- False =>
        match type of Hin with In _ (acc_of Bus (life Bus ?f)) =>
          match goal with Hf : fibers Bus _ _ = Some f |- _ => exact (Old _ _ Hf Hin) end end end).
    all: try (destruct Hin; fail).
    all: try (exfalso;
      match goal with Hf : fibers Bus _ _ = Some ?f, Hl : life Bus ?f = _ |- _ =>
        apply (Old _ _ Hf); rewrite Hl; cbn;
        first [ exact Hin | right; exact Hin | (destruct Hin as [E|Hin]; [discriminate E | exact Hin]) ] end).
    destruct Hin as [_|Hin]; [|exfalso; apply (Old _ _ Heqo); rewrite Heql; exact Hin].
    exists a; split; [cbn; rewrite Nat.eqb_refl; reflexivity|].
    cbn; apply (Recovery.OpIn_Sub Bus a (POp k0 a κ)); [exact (proj1 (pv_fib _ _ _ PV n f Heqo) _ _ _ Heql) | apply Recovery.op_here].
  Qed.

  Lemma osrc_step (γ γ' : State) ℓ :
    WF γ -> Prov Bus prog γ -> OpSrc γ -> step γ ℓ = Some γ' -> OpSrc γ'.
  Proof.
    intros W PV O H x f' k p t g Hx Hin.
    destruct (Nat.eq_dec x (next Bus γ)) as [->|Hne].
    - rewrite (fresh_acc γ γ' ℓ f' W H Hx) in Hin; destruct Hin.
    - destruct (ReactSurv.fiber_step K_eq_dec Bus prog γ γ' ℓ x f' H Hx Hne) as (f & Hf & Ec & _ & _ & Hacc & _).
      destruct (Hacc _ Hin) as [Ho|Hu].
      + destruct (O x f k p t g Hf Ho) as (a & Hl & Hb).
        destruct (proj2 (pv_fib _ _ _ PV x f Hf) k p t g Ho) as (_ & Ht & _).
        exists a; rewrite (oplog_step γ γ' ℓ t H Ht), Ec; auto.
      + cbn in Hu; subst t; exact (new_op_item γ γ' ℓ x f' k p g PV H Hx Hne Hin).
  Qed.

  Lemma osrc_run (γ γ' : State) ls :
    WF γ -> Prov Bus prog γ -> OpSrc γ -> run γ ls = Some γ' -> OpSrc γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ W PV O H; [injection H as <-; exact O|].
    destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    exact (IH γ1 (preservation _ _ _ _ _ _ W Hs) (prov_step _ _ _ _ _ _ W PV Hs) (osrc_step γ γ1 ℓ W PV O Hs) H).
  Qed.

  (** Handler indices from the components: when every registration in a
      body names a handler of that component, every reaction an emit
      triggers names a handler. *)
  Definition HandlersNamed : Prop :=
    forall c a i, Recovery.OpIn Bus a (body Bus (prog c)) -> IsReg a i ->
      nth_error (reacts Bus (prog c)) i <> None.

  Lemma emit_named (γ : State) k :
    EInv γ -> OpSrc γ -> HandlersNamed ->
    forall n f i, In (OReact n i) (emit_labels γ k) -> fibers Bus γ n = Some f ->
      nth_error (reacts Bus (prog (comp Bus f))) i <> None.
  Proof.
    intros I O HN n f i Hin Hf.
    destruct (binds Bus γ k) as [b|] eqn:Hb; [|unfold emit_labels in Hin; rewrite Hb in Hin; destruct Hin].
    destruct (emit_exact γ k b I Hb) as (L & E & _ & HL).
    rewrite E in Hin; apply in_map_iff in Hin as (((t, n'), i') & Eq & HinL); cbn in Eq.
    injection Eq as -> ->.
    destruct (proj1 (HL t n i) HinL) as ((g & a & Hops & Hlog & Hr) & _).
    unfold opsAt in Hops; rewrite Hf in Hops; apply ops_of_in in Hops.
    destruct (O n f _ _ _ _ Hf Hops) as (a' & Hlog' & Hsrc).
    rewrite Hlog in Hlog'; injection Hlog' as <-.
    exact (HN _ a i Hsrc Hr).
  Qed.

  (** ** An emit runs to the end

      [deliver] asks what [O-React] asks of the reactor: Active and not
      being disposed. Two more things can stop a reaction: a handler index
      with no handler, and a handler component whose provides clash. When
      every handler index of the emit names a handler that provides
      nothing, the whole emit runs ([emit_runs]), from a state that is
      only well formed: each reaction
      only spawns a fresh child and adds its undo item to the reactor, so
      the reactors still to come stay Active and not disposed. *)
  Lemma emit_label_shape (γ : State) k ℓ :
    In ℓ (emit_labels γ k) ->
    exists n i f, ℓ = OReact n i /\ fibers Bus γ n = Some f /\
      is_active Bus (life Bus f) = true /\ disposed Bus f = false.
  Proof.
    unfold emit_labels; destruct (binds Bus γ k) as [b|]; [|intros []].
    intros Hin; apply in_flat_map in Hin as (h & _ & Hin); unfold deliver in Hin.
    destruct (holder γ k (fst h)) as [n|]; [|destruct Hin].
    destruct (fibers Bus γ n) as [f|] eqn:Ef; [|destruct Hin].
    destruct (is_active Bus (life Bus f) && negb (disposed Bus f)) eqn:Ea; [|destruct Hin].
    apply andb_true_iff in Ea as [Ea Ed]; apply negb_true_iff in Ed.
    destruct Hin as [<-|[]]; exists n, (snd h), f; auto.
  Qed.

  Lemma conflict_none (γ : State) c : provs Bus (prog c) = [] -> conflict K_eq_dec Bus prog γ c = false.
  Proof.
    intros Hp; unfold conflict; destruct (existsb _ (names Bus γ)) eqn:E; [|reflexivity].
    apply existsb_exists in E as (m & _ & Hm).
    destruct (fibers Bus γ m); [|discriminate]; unfold overlaps in Hm; rewrite Hp in Hm; discriminate.
  Qed.

  (** The reactors of [γ] still to react, in [δ]. *)
  Definition Keep (γ δ : State) : Prop :=
    next Bus γ <= next Bus δ /\
    forall n f, fibers Bus γ n = Some f -> is_active Bus (life Bus f) = true -> disposed Bus f = false ->
      exists f', fibers Bus δ n = Some f' /\ comp Bus f' = comp Bus f /\
        is_active Bus (life Bus f') = true /\ disposed Bus f' = false.

  Lemma keep_refl (γ : State) : Keep γ γ.
  Proof. split; [reflexivity|]; intros n f Hf Ha Hd; exists f; auto. Qed.

  Lemma keep_react (γ δ : State) n i f acc w c :
    WF γ -> Keep γ δ -> fibers Bus δ n = Some f -> life Bus f = Calculus.Active Bus acc w ->
    disposed Bus f = false -> nth_error (reacts Bus (prog (comp Bus f))) i = Some c ->
    provs Bus (prog c) = [] ->
    exists δ', step δ (OReact n i) = Some δ' /\ Keep γ δ'.
  Proof.
    intros W [Hle HK] Hf Hl Hd Hc Hp.
    eexists; split.
    - cbn [step]; rewrite Hf, Hl, Hc, Hd, (conflict_none δ c Hp); reflexivity.
    - split; [cbn; lia|].
      intros x fx Hx Ha Hdx; destruct (HK x fx Hx Ha Hdx) as (f' & Hf' & Ec & Ea & Ed).
      pose proof (wf_names _ _ _ _ W x fx Hx) as Hlt.
      cbn; unfold fupd.
      destruct (Nat.eqb_spec x n) as [->|Hne].
      + eexists; split; [reflexivity|]; cbn.
        rewrite Hf in Hf'; injection Hf' as <-; auto.
      + destruct (Nat.eqb_spec x (next Bus δ)) as [->|Hne']; [lia|].
        exists f'; auto.
  Qed.

  Theorem emit_runs (γ : State) k :
    WF γ ->
    (forall n f i, In (OReact n i) (emit_labels γ k) -> fibers Bus γ n = Some f ->
       exists c, nth_error (reacts Bus (prog (comp Bus f))) i = Some c /\ provs Bus (prog c) = []) ->
    exists γ', EmitStep γ k γ'.
  Proof.
    intros W Hi.
    assert (Gen : forall ls, (forall ℓ, In ℓ ls -> In ℓ (emit_labels γ k)) ->
                  forall δ, Keep γ δ -> exists δ', run δ ls = Some δ').
    { induction ls as [|ℓ ls IH]; intros Hsub δ HK; [exists δ; reflexivity|].
      destruct (emit_label_shape γ k ℓ (Hsub ℓ (or_introl eq_refl))) as (n & i & f & -> & Hf & Ha & Hd).
      destruct (proj2 HK n f Hf Ha Hd) as (f' & Hf' & Ec & Ea' & Ed').
      destruct (life Bus f') as [| |acc w|] eqn:Hl; try discriminate.
      destruct (Hi n f i (Hsub _ (or_introl eq_refl)) Hf) as (c & Hc & Hp).
      rewrite <- Ec in Hc.
      destruct (keep_react γ δ n i f' acc w c W HK Hf' Hl Ed' Hc Hp) as (δ' & Hs & HK').
      destruct (IH (fun ℓ' H => Hsub ℓ' (or_intror H)) δ' HK') as (δ'' & Hr).
      exists δ''; cbn [run_labels]; rewrite Hs; exact Hr. }
    exact (Gen (emit_labels γ k) (fun _ H => H) γ (keep_refl γ)).
  Qed.

  (** Handler indices that name handlers, when handlers provide nothing,
      give [emit_runs]'s premise. *)
  Lemma emit_handlers (γ : State) k :
    (forall c c', In c (reacts Bus (prog c')) -> provs Bus (prog c) = []) ->
    (forall n f i, In (OReact n i) (emit_labels γ k) -> fibers Bus γ n = Some f ->
       nth_error (reacts Bus (prog (comp Bus f))) i <> None) ->
    forall n f i, In (OReact n i) (emit_labels γ k) -> fibers Bus γ n = Some f ->
      exists c, nth_error (reacts Bus (prog (comp Bus f))) i = Some c /\ provs Bus (prog c) = [].
  Proof.
    intros Hh Hi n f i Hin Hf; pose proof (Hi n f i Hin Hf) as Hn.
    destruct (nth_error (reacts Bus (prog (comp Bus f))) i) as [c|] eqn:Hc; [|contradiction].
    exists c; split; [reflexivity | exact (Hh c (comp Bus f) (nth_error_In _ _ Hc))].
  Qed.

  (** From the components alone: at a reachable state, when every
      registration names a handler of its component and handlers provide
      nothing, every emit runs to the end. *)
  Corollary emit_runs_reachable
      (HE : forall c k s P, Sub Bus (@PProvide K Bus C k s P) (body Bus (prog c)) -> s = [])
      ls (γ : State) k :
    run (@init K Bus C) ls = Some γ ->
    (forall c c', In c (reacts Bus (prog c')) -> provs Bus (prog c) = []) ->
    HandlersNamed ->
    exists γ', EmitStep γ k γ'.
  Proof.
    intros H Hh HN.
    pose proof (einv_run HE _ γ ls einv_init H) as I.
    pose proof (osrc_run _ γ ls (wf_init K_eq_dec Bus prog) (prov_init Bus prog) osrc_init H) as O.
    exact (emit_runs γ k (proj1 I) (emit_handlers γ k Hh (emit_named γ k I O HN))).
  Qed.

  (** ** E3: Cordis' delivery, for comparison *)

  (** Both Cordis copies call every hook still registered (upstream
      8dece7f events.ts:189-193, dsh 9e7a095 events.ts:242-247), whatever state its
      fiber is in: the (fiber, handler) pairs it reaches. *)
  Definition emit_targets_c (γ : State) (k : K) : list (nat * nat) :=
    match binds Bus γ k with
    | Some b => flat_map (fun h => match holder γ k (fst h) with
                                   | Some n => [(n, snd h)]
                                   | None => []
                                   end) (bst Bus b)
    | None => []
    end.
End Events.
