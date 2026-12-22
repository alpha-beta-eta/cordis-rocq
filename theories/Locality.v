(** * Reach of a change on the static assembly (docs/properties/LOCALITY.md, M0–M2)

    [Predict.act] reads a list of components and says which of them end
    Active. Read as Datalog it is a positive program, so:

    - [act_mono] (M0): adding components never turns a prediction off,
      provision conflicts or not; the non-monotone part of the core is
      the realized assembly, where a second provider fails with
      [EConflict];
    - [act_frame]: two lists that agree outside a set [P] of components
      give the same prediction outside [P]'s cone, the components that
      declare a key [P] may provide, transitively ([Cone]);
    - [add_keeps], [add_frame] (M1) and [remove_only_off],
      [remove_frame] (M2): adding or removing [P] changes predictions in
      [Cone P] only, and adding only switches predictions on, removing
      only off; [impact_in_cone]: the impact set of a removal lies in
      the cone; [impact_exact]: when each key has one provider in the
      list, the impact set is exactly the predicted-on part of the cone
      within the list ([ConeIn]), so the cone cannot be shrunk;
    - [settled_frame]: through [predict_settled], two settled states with
      no failure whose present components agree outside [P] agree on the
      activity of every fiber whose component is outside [Cone P]; no
      bound on the rank is asked (the fuel is the largest rank present).

    The cone is computed from the component table alone, so it
    over-approximates the set whose prediction changes. Only the Active
    set is covered here; that bindings outside the cone agree is
    [LocalityBinds.settled_frame_binds]. *)

From Stdlib Require Import List Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Waits Predict.
Import ListNotations.

Section Locality.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation act := (act K_eq_dec Σ prog).
  Local Notation predict := (predict K_eq_dec Σ prog).

  Lemma In_kmem k ks : In k ks -> kmem K_eq_dec k ks = true.
  Proof.
    intros H; unfold kmem; apply existsb_exists; exists k; split; [exact H|].
    unfold keqb; destruct (K_eq_dec k k); congruence.
  Qed.

  (** ** M0: the prediction is monotone in the list *)
  Theorem act_mono (L L' : list C) :
    incl L L' -> forall j c, act L j c = true -> act L' j c = true.
  Proof.
    intros Hinc j; induction j as [|j IH]; intros c H; [discriminate|].
    cbn in H |- *; rewrite forallb_forall in H |- *; intros k Hk.
    destruct (proj1 (existsb_exists _ _) (H k Hk)) as (c' & Hc' & Hb).
    apply andb_true_iff in Hb as [Hp Ha].
    apply existsb_exists; exists c'; split; [exact (Hinc c' Hc')|].
    rewrite Hp; cbn; exact (IH c' Ha).
  Qed.

  Corollary predict_mono (L L' : list C) Rb c :
    incl L L' -> predict L Rb c = true -> predict L' Rb c = true.
  Proof. intros Hinc; exact (act_mono L L' Hinc (S Rb) c). Qed.

  (** ** The cone of a set of components *)

  (** [c'] may provide a key [c] declares. *)
  Definition Feeds (c' c : C) : Prop := exists k, In k (cprovs c') /\ In k (cdeps c).

  (** The components a change to [P] can reach: [P] itself, and whatever
      declares a key a component of the cone may provide, the edges
      going through components that satisfy [M]. With [M] everywhere
      true this is [Cone], read off the component table alone; with [M]
      the components present it is the cone within a list. *)
  Inductive ConeIn (M P : C -> Prop) : C -> Prop :=
  | cone_base c : P c -> ConeIn M P c
  | cone_step c' c : ConeIn M P c' -> M c' -> Feeds c' c -> ConeIn M P c.

  Definition Cone (P : C -> Prop) : C -> Prop := ConeIn (fun _ => True) P.

  (** Two lists agree outside [P]. *)
  Definition AgreeOut (P : C -> Prop) (L L' : list C) : Prop :=
    forall c, ~ P c -> (In c L <-> In c L').

  (** ** Outside the cone the prediction does not move *)

  (** The cone may be taken within any [M] covering both lists: [act]
      consults only the components of the list it reads. *)
  Theorem act_frame_in M P (L L' : list C) :
    (forall c, In c L \/ In c L' -> M c) -> AgreeOut P L L' ->
    forall j c, ~ ConeIn M P c -> act L j c = act L' j c.
  Proof.
    intros HM HA j; induction j as [|j IH]; intros c Nc; [reflexivity|].
    cbn; apply forallb_ext_in; intros k Hk.
    (* a component of either list providing [k] feeds [c], so it is
       outside the cone too *)
    assert (G : forall c', In c' L \/ In c' L' -> kmem K_eq_dec k (cprovs c') = true ->
                  ~ ConeIn M P c').
    { intros c' Hin Hp Hc'; apply Nc; apply (cone_step M P c' c Hc' (HM c' Hin)).
      exists k; split; [exact (kmem_In K_eq_dec k _ Hp) | exact Hk]. }
    apply eq_true_iff_eq; rewrite !existsb_exists; split.
    - intros (c' & Hin & Hb); apply andb_true_iff in Hb as [Hp Ha].
      assert (N' := G c' (or_introl Hin) Hp).
      exists c'; split.
      + apply (HA c'); [intros Pc; apply N'; exact (cone_base M P c' Pc) | exact Hin].
      + rewrite Hp, <- (IH c' N'); exact Ha.
    - intros (c' & Hin & Hb); apply andb_true_iff in Hb as [Hp Ha].
      assert (N' := G c' (or_intror Hin) Hp).
      exists c'; split.
      + apply (HA c'); [intros Pc; apply N'; exact (cone_base M P c' Pc) | exact Hin].
      + rewrite Hp, (IH c' N'); exact Ha.
  Qed.

  Theorem act_frame P (L L' : list C) :
    AgreeOut P L L' -> forall j c, ~ Cone P c -> act L j c = act L' j c.
  Proof. intros HA; exact (act_frame_in _ P L L' (fun _ _ => I) HA). Qed.

  Corollary predict_frame P (L L' : list C) Rb c :
    AgreeOut P L L' -> ~ Cone P c -> predict L Rb c = predict L' Rb c.
  Proof. intros HA Nc; exact (act_frame P L L' HA (S Rb) c Nc). Qed.

  (** ** M1: adding components *)
  Definition InList (Ps : list C) : C -> Prop := fun c => In c Ps.

  Lemma agree_app (L Ps : list C) : AgreeOut (InList Ps) L (L ++ Ps).
  Proof.
    intros c Nc; rewrite in_app_iff; split; [intros H; left; exact H|].
    intros [H|H]; [exact H | contradiction].
  Qed.

  (** Adding [Ps] keeps every prediction that was on. *)
  Theorem add_keeps (L Ps : list C) Rb c :
    predict L Rb c = true -> predict (L ++ Ps) Rb c = true.
  Proof. apply predict_mono; intros x Hx; apply in_app_iff; left; exact Hx. Qed.

  (** Outside the cone of [Ps], adding it changes nothing. *)
  Theorem add_frame (L Ps : list C) Rb c :
    ~ Cone (InList Ps) c -> predict (L ++ Ps) Rb c = predict L Rb c.
  Proof. intros Nc; symmetry; exact (predict_frame _ L (L ++ Ps) Rb c (agree_app L Ps) Nc). Qed.

  (** ** M2: removing components *)
  Definition remove_all (Ps L : list C) (dec : forall x y : C, {x = y} + {x <> y}) : list C :=
    filter (fun c => negb (existsb (fun p => if dec c p then true else false) Ps)) L.

  Section Remove.
    Variable C_eq_dec : forall x y : C, {x = y} + {x <> y}.
    Local Notation rem Ps L := (remove_all Ps L C_eq_dec).

    Lemma in_rem Ps L c : In c (rem Ps L) <-> In c L /\ ~ In c Ps.
    Proof.
      unfold remove_all; rewrite filter_In, negb_true_iff; split.
      - intros [H Hn]; split; [exact H|]; intros Hp.
        assert (E : existsb (fun p => if C_eq_dec c p then true else false) Ps = true)
          by (apply existsb_exists; exists c; split; [exact Hp|]; destruct (C_eq_dec c c); congruence).
        congruence.
      - intros [H Hp]; split; [exact H|].
        destruct (existsb _ Ps) eqn:E; [|reflexivity].
        destruct (proj1 (existsb_exists _ _) E) as (p & Hin & Hc).
        destruct (C_eq_dec c p) as [->|]; [contradiction | discriminate].
    Qed.

    Lemma agree_rem Ps L : AgreeOut (InList Ps) L (rem Ps L).
    Proof.
      intros c Nc; rewrite in_rem; split; [intros H; split; [exact H | exact Nc] | intros [H _]; exact H].
    Qed.

    (** Removing [Ps] only turns predictions off. *)
    Theorem remove_only_off Ps L Rb c :
      predict (rem Ps L) Rb c = true -> predict L Rb c = true.
    Proof. apply predict_mono; intros x Hx; apply in_rem in Hx as [Hx _]; exact Hx. Qed.

    (** Outside the cone of [Ps], removing it changes nothing. *)
    Theorem remove_frame Ps L Rb c :
      ~ Cone (InList Ps) c -> predict (rem Ps L) Rb c = predict L Rb c.
    Proof. intros Nc; symmetry; exact (predict_frame _ L (rem Ps L) Rb c (agree_rem Ps L) Nc). Qed.

    (** The impact set of a removal, the components whose prediction it
        turns off, lies in the cone (doubly negated: membership in [Cone]
        is not decidable for an arbitrary [C]; [remove_frame] is the
        contrapositive). *)
    Theorem impact_in_cone Ps L Rb c :
      predict L Rb c = true -> predict (rem Ps L) Rb c = false -> ~ ~ Cone (InList Ps) c.
    Proof.
      intros H1 H2 Nc; rewrite (remove_frame Ps L Rb c Nc), H1 in H2; discriminate.
    Qed.

    (** ** Exactness: under unique providers the impact set is the cone *)

    (** Each key is provided by at most one component of [L]. *)
    Definition UniqueProv (L : list C) : Prop :=
      forall k c1 c2, In c1 L -> In c2 L -> In k (cprovs c1) -> In k (cprovs c2) -> c1 = c2.

    (** Within [L], everything the cone of [Ps] reaches, [Ps] aside, is
        predicted off once [Ps] is gone: the key it declares has one
        provider in [L], which is gone or itself off. *)
    Theorem cone_off Ps L :
      UniqueProv L -> forall c, ConeIn (InList L) (InList Ps) c -> ~ In c Ps ->
      forall j, act (rem Ps L) j c = false.
    Proof.
      intros U c Hc; induction Hc as [c Pc|c' c _ IH Hm F]; intros Nc j; [contradiction|].
      destruct j as [|j]; [reflexivity|]; cbn.
      destruct F as (k & Hp & Hk).
      apply not_true_iff_false; intros H; rewrite forallb_forall in H.
      destruct (proj1 (existsb_exists _ _) (H k Hk)) as (c'' & Hin & Hb).
      apply andb_true_iff in Hb as [Hp'' Ha].
      apply in_rem in Hin as [HinL NPs].
      assert (E : c'' = c') by exact (U k c'' c' HinL Hm (kmem_In K_eq_dec k _ Hp'') Hp).
      subst c''; rewrite (IH NPs j) in Ha; discriminate.
    Qed.

    (** M2, exact: a component of [L] outside [Ps] that was predicted on
        is turned off by removing [Ps] exactly when it is in the cone of
        [Ps] within [L] (the impact set of Abate et al., for an assembly
        that is forced rather than chosen). *)
    Theorem impact_exact Ps L Rb c :
      UniqueProv L -> ~ In c Ps -> predict L Rb c = true ->
      (predict (rem Ps L) Rb c = false <-> ~ ~ ConeIn (InList L) (InList Ps) c).
    Proof.
      unfold Predict.predict; intros U Nc H1; split.
      - intros H2 N.
        assert (HM : forall x, In x L \/ In x (rem Ps L) -> InList L x)
          by (intros x [Hx|Hx]; [exact Hx | apply in_rem in Hx as [Hx _]; exact Hx]).
        rewrite (act_frame_in _ _ L (rem Ps L) HM (agree_rem Ps L) (S Rb) c N), H2 in H1; discriminate.
      - intros NN; apply not_true_iff_false; intros H2; apply NN; intros Hc.
        rewrite (cone_off Ps L U c Hc Nc (S Rb)) in H2; discriminate.
    Qed.
  End Remove.

  (** ** At settled states *)

  Lemma in_list_max_rank (rank : C -> nat) (l : list C) c : In c l -> rank c <= list_max (map rank l).
  Proof.
    intros Hc.
    assert (H : Forall (fun x => x <= list_max (map rank l)) (map rank l)) by (apply list_max_le; reflexivity).
    rewrite Forall_forall in H; apply H, in_map, Hc.
  Qed.

  (** Two settled states with no failure whose present components agree
      outside [P] agree on the activity of fibers outside [P]'s cone. No
      bound on the rank is needed: the lists of present components are
      finite, and the fuel is the largest rank in them. *)
  Theorem settled_frame (rank : C -> nat) (Hrank : forall c c', Above Σ prog c c' -> rank c < rank c')
      P (γ γ' : State) L L' n f n' f' :
    CInv0 K_eq_dec Σ prog γ -> settled Σ prog γ -> NoFailed Σ γ ->
    CInv0 K_eq_dec Σ prog γ' -> settled Σ prog γ' -> NoFailed Σ γ' ->
    (forall c, In c L <-> exists m fm, fibers γ m = Some fm /\ fcomp fm = c) ->
    (forall c, In c L' <-> exists m fm, fibers γ' m = Some fm /\ fcomp fm = c) ->
    AgreeOut P L L' ->
    fibers γ n = Some f -> fibers γ' n' = Some f' -> fcomp f = fcomp f' -> ~ Cone P (fcomp f) ->
    is_active (life f) = is_active (life f').
  Proof.
    intros CI St NF CI' St' NF' HL HL' HA Hn Hn' Hc Nc.
    set (Rb := list_max (map rank (L ++ L'))).
    assert (B : forall c, In c L -> rank c <= Rb)
      by (intros c Hc'; apply in_list_max_rank, in_or_app; left; exact Hc').
    assert (B' : forall c, In c L' -> rank c <= Rb)
      by (intros c Hc'; apply in_list_max_rank, in_or_app; right; exact Hc').
    pose proof (predict_settled K_eq_dec Σ prog rank Hrank Rb γ L n f B CI St NF HL Hn) as E.
    pose proof (predict_settled K_eq_dec Σ prog rank Hrank Rb γ' L' n' f' B' CI' St' NF' HL' Hn') as E'.
    rewrite <- Hc in E'.
    pose proof (predict_frame P L L' Rb (fcomp f) HA Nc) as F.
    apply eq_true_iff_eq; rewrite E, E', F; reflexivity.
  Qed.
End Locality.
