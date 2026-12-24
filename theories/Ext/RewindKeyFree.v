(** * Rewind keeps key-free items: rt.js's [keptBy] is an instance of [Kept]
    (edsl/EDSL.md, section 32)

    Since 2026-12-24 rt.js's local rewind keeps, besides puts and reads on
    keys outside the changed set, two kinds of undo entries whatever keys
    changed: resource acquisitions and [on] registrations. [Ext/Rewind.v]'s
    [Kept ks acc] admits only operations ([UOp]) on keys outside [ks]. This
    file shows that the wider rule needs no new kind of item: read through
    the calculus, it is [Kept] itself, so [es_done] applies and every
    theorem of [Ext/Rewind.v] (safety, recovery, confluence, settling)
    covers the runs it allows.

    Reading rt.js's entries in the calculus ([EncE], [Enc]):
    - a put or a read on [k] is an operation on [k] (a [UOp k]);
    - a resource acquisition is an operation on a resource key [kr], as in
      [errors/theories/Resource.v] (an operation the service marks as an
      acquisition; the managed state records the handle). [kr] belongs to
      the outside world: it is not one of the keys an EDSL program declares,
      and rt.js computes the changed set [ks] from declared keys only;
    - an [on] registration is no item at all: in the calculus the handlers
      are the component's [reacts], run only for an Active fiber (rule
      [O-React]), and rewinding never removes them;
    - an [each] registration is likewise no item; its members, the
      reaction children and the plugins it spawns are [USpawn] items;
    - a [provide] is a [UProv] item.
    Each entry carries rt.js's [par] flag: it was made inside a par region.

    Results:
    - [rt_kept]: if rt.js's [keptBy ks] holds for the entries and [kr] is
      not in [ks], the encoded accumulator satisfies [Kept ks];
      [rt_ks_world]: [kr] is not in [ks] when [ks] lists declared keys and
      [kr] is not declared;
    - [rt_nosp]: no spawn entries (rt.js's [_rewindKeys] requires it) gives
      [NoSp], the premise of [es_rewind];
    - [rt_done]: so the [es_done] step that rt.js takes is an extended step;
    - [rt_kept_old]: the earlier rule (puts and reads only) implies the
      wider one, so every rewind rt.js took before is still taken;
    - [rt_needs_world]: the condition on [kr] cannot be dropped: if [kr]
      were among the dropped keys, no accumulator holding an acquisition
      would be [Kept].

    What this does not say. The encoding is the modelling claim: a
    resource is an operation on a world key whose provider does not
    change while the fiber rewinds, and [on] registrations behave as the
    component's static reactions (rt.js registers them when the program
    executes [on]; for an Active fiber, the only one events reach, the
    program has run to the end). The resume point is relational ([Tr],
    [Corr]), as in [Ext/Rewind.v]. *)

From Stdlib Require Import List Bool.
From Cordis Require Import Prelude Service Calculus Episode.
From Cordis Require Import Ext.Rewind.
Import ListNotations.

Section RewindKeyFree.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service).
  (** The world key resource acquisitions operate on. *)
  Variable kr : K.

  Local Notation Undo := (@Undo K Σ).
  Local Notation kmem := (kmem K_eq_dec).

  (** ** rt.js's undo entries *)
  Inductive Entry : Type :=
  | EPut (k : K)
  | ERead (k : K)
  | ERes
  | EOn
  | EEach
  | ESpawn (m : nat)
  | EProv (k : K).

  Record REnt : Type := mkREnt { ent : Entry; epar : bool }.

  (** rt.js's [keptBy] (edsl/runtime/rt.js): every entry is a resource,
      an [on] registration, or a put or read on a key outside [ks]; and
      the top entry was not made inside a par region. *)
  Definition okE (ks : list K) (e : Entry) : bool :=
    match e with
    | ERes | EOn => true
    | EPut k | ERead k => negb (kmem k ks)
    | _ => false
    end.
  Definition top_par (es : list REnt) : bool :=
    match es with e :: _ => epar e | [] => false end.
  Definition keptBy (ks : list K) (es : list REnt) : bool :=
    forallb (fun e => okE ks (ent e)) es && negb (top_par es).

  (** The rule before 2026-12-24: puts and reads only. *)
  Definition okE_old (ks : list K) (e : Entry) : bool :=
    match e with
    | EPut k | ERead k => negb (kmem k ks)
    | _ => false
    end.
  Definition keptBy_old (ks : list K) (es : list REnt) : bool :=
    forallb (fun e => okE_old ks (ent e)) es && negb (top_par es).

  (** ** Reading the entries in the calculus *)
  Inductive EncE : Entry -> list Undo -> Prop :=
  | enc_put k p t g : EncE (EPut k) [UOp Σ k p t g]
  | enc_read k p t g : EncE (ERead k) [UOp Σ k p t g]
  | enc_res p t g : EncE ERes [UOp Σ kr p t g]
  | enc_on : EncE EOn []
  | enc_each : EncE EEach []
  | enc_spawn m : EncE (ESpawn m) [USpawn Σ m]
  | enc_prov k p : EncE (EProv k) [UProv Σ k p].

  Inductive Enc : list REnt -> list Undo -> Prop :=
  | enc_nil : Enc [] []
  | enc_cons e u es acc : EncE (ent e) u -> Enc es acc -> Enc (e :: es) (u ++ acc).

  (** ** Soundness *)
  Lemma ence_kept ks e u :
    okE ks e = true -> kmem kr ks = false -> EncE e u -> Kept K_eq_dec Σ ks u.
  Proof.
    intros Hok Hkr He x Hx; destruct He; cbn in Hok, Hx;
      try discriminate; try contradiction;
      destruct Hx as [<- | []]; do 4 eexists; split; try reflexivity;
      try exact Hkr; apply negb_true_iff; exact Hok.
  Qed.

  Lemma kept_app ks u acc : Kept K_eq_dec Σ ks u -> Kept K_eq_dec Σ ks acc -> Kept K_eq_dec Σ ks (u ++ acc).
  Proof. intros H1 H2 x Hx; apply in_app_or in Hx as [Hx | Hx]; [apply H1 | apply H2]; exact Hx. Qed.

  Lemma enc_kept ks es acc :
    Enc es acc -> forallb (fun e => okE ks (ent e)) es = true -> kmem kr ks = false -> Kept K_eq_dec Σ ks acc.
  Proof.
    intros H; induction H as [| e u es acc He _ IH]; intros Hall Hkr.
    - intros x [].
    - cbn in Hall; apply andb_true_iff in Hall as [Hh Ht].
      apply kept_app; [exact (ence_kept ks (ent e) u Hh Hkr He) | exact (IH Ht Hkr)].
  Qed.

  Theorem rt_kept ks es acc :
    Enc es acc -> keptBy ks es = true -> kmem kr ks = false -> Kept K_eq_dec Σ ks acc.
  Proof.
    unfold keptBy; intros He Hk Hkr; apply andb_true_iff in Hk as [Hall _].
    exact (enc_kept ks es acc He Hall Hkr).
  Qed.

  (** rt.js's changed set lists declared keys; the world key is not one. *)
  Lemma rt_ks_world (decl ks : list K) :
    (forall k, In k ks -> In k decl) -> ~ In kr decl -> kmem kr ks = false.
  Proof.
    intros Hsub Hkr; unfold Calculus.kmem.
    apply not_true_iff_false; intros Hm.
    apply existsb_exists in Hm as [k [Hk Heq]].
    unfold keqb in Heq; destruct (K_eq_dec kr k) as [<- | _]; [| discriminate].
    exact (Hkr (Hsub kr Hk)).
  Qed.

  Lemma okE_old_new ks e : okE_old ks e = true -> okE ks e = true.
  Proof. destruct e; cbn; congruence. Qed.

  Theorem rt_kept_old ks es : keptBy_old ks es = true -> keptBy ks es = true.
  Proof.
    unfold keptBy_old, keptBy; intros H; apply andb_true_iff in H as [Hall Hp].
    apply andb_true_iff; split; [| exact Hp].
    apply forallb_forall; intros e He.
    apply okE_old_new; exact (proj1 (forallb_forall _ _) Hall e He).
  Qed.

  (** ** No spawn entries: [NoSp], the premise of [es_rewind] *)
  Theorem rt_nosp es acc :
    Enc es acc -> (forall e, In e es -> forall m, ent e <> ESpawn m) -> NoSp Σ acc.
  Proof.
    intros H; induction H as [| e u es acc He _ IH]; intros Hns m Hm.
    - exact Hm.
    - apply in_app_or in Hm as [Hm | Hm].
      + remember (ent e) as x eqn:Hx.
        destruct He as [k p t g | k p t g | p t g | | | m1 | k p]; cbn in Hm; try contradiction;
          destruct Hm as [Hm | []]; try discriminate.
        injection Hm as ->; exact (Hns e (or_introl eq_refl) m (eq_sym Hx)).
      + exact (IH (fun e' He' => Hns e' (or_intror He')) m Hm).
  Qed.

  (** ** The condition on [kr] is needed *)
  Theorem rt_needs_world ks es acc :
    Enc es acc -> In ERes (map ent es) -> kmem kr ks = true -> ~ Kept K_eq_dec Σ ks acc.
  Proof.
    intros H; induction H as [| e u es acc He _ IH]; intros Hin Hkr Hk; [exact Hin |].
    cbn in Hin; destruct Hin as [Hin | Hin].
    - rewrite Hin in He; inversion He; subst.
      destruct (Hk (UOp Σ kr p t g) (or_introl eq_refl)) as (k & p' & t' & g' & Heq & Hm).
      injection Heq as -> _ _ _; congruence.
    - apply (IH Hin Hkr); intros x Hx; apply Hk, in_or_app; right; exact Hx.
  Qed.

  (** ** The step rt.js takes is an extended step *)
  Context {C : Type} (prog : C -> @Component K Σ C) (drop : C -> list K -> C).

  Theorem rt_done orch γ ph n f ks es acc w P :
    fibers Σ γ n = Some f -> ph n = PRew ks -> life Σ f = Unloading Σ acc w None ->
    Enc es acc -> keptBy ks es = true -> kmem kr ks = false ->
    (exists evs, Tr K_eq_dec Σ prog (drop (comp Σ f) ks) (rho K_eq_dec Σ γ (wdrop K_eq_dec ks w)) evs P /\
                 Corr K_eq_dec Σ prog γ (drop (comp Σ f) ks) (wdrop K_eq_dec ks w) acc evs) ->
    EStep K_eq_dec Σ prog drop orch γ ph
      (set_fiber Σ γ n (mkFiber Σ (drop (comp Σ f) ks) (parent Σ f) (disposed Σ f)
                          (Loading Σ P acc (wdrop K_eq_dec ks w))))
      (phset ph n (PWait (comp Σ f) ks)).
  Proof.
    intros Hf Hph Hl He Hk Hkr Htr.
    eapply es_done; eauto.
    exact (rt_kept ks es acc He Hk Hkr).
  Qed.
End RewindKeyFree.
