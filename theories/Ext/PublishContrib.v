(** * The published contribution table (docs/extensions/PUBLISH.md, stage P2)

    [Ext/Publish.v] and [Ext/PublishRewind.v] read on contribution keys
    ([Services/Contrib.v]). [published γ k p]: the initial entries of
    provision [p] and the contributions of Active fibers to it.

    - [raw_split]: the binding's state is, up to [Permutation], the
      published entries and the unpublished ones.
    - [contrib_published_settled]: in a settled state it is the published
      entries, so every name resolves alike in both.
    - [contrib_loading_invisible]: a load that has not committed, its
      failure and its undo leave the published table as it is, on every key
      the fiber does not own.
    - [seen_private]: a reader with tag [q] sees the published entries and
      its own unpublished ones ([seen]); a private name then resolves
      exactly as in the raw table.
    - [contrib_rewind_published]: after a rewind that never resumes, every
      name resolves in the published table as after full reloads. It asks
      only that operations meet under [ContribConf.vmeet]. *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  Progress Termination Confluence StateInv Episode Compose Contrib ContribConf.
From Cordis Require Import Ext.Rewind Ext.Publish Ext.PublishRewind.
Import ListNotations.

Section PublishContrib.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Tag Name V : Type).
  Context (tag_eq_dec : forall x y : Tag, {x = y} + {x <> y}).
  Context (name_eq_dec : forall x y : Name, {x = y} + {x <> y}).
  Context (v_eq_dec : forall x y : V, {x = y} + {x <> y}).
  Context (public : Name -> bool) (prio : V -> nat).

  Local Notation CS := (Contrib Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation Entry := (Entry Tag Name V).
  Local Notation resolve := (Contrib.resolve Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation resolve_perm := (resolve_perm Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation vmeet := (vmeet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).

  Context {C : Type} (prog : C -> @Component K CS C).
  Local Notation State := (@State K CS C).
  Local Notation SInvW := (SInvW K_eq_dec CS prog).
  Local Notation pub := (pub CS).

  (** ** The published table *)
  Definition ent (a : Op CS) : list Entry := match a with Contribute e => [e] | Read _ _ => [] end.

  Definition ini (γ : State) (p : nat) : list Entry :=
    match inilog CS γ p with Some s0 => s0 | None => [] end.

  Definition published (γ : State) (k : K) (p : nat) : list Entry :=
    ini γ p ++ flat_map ent (pub_ops K_eq_dec CS γ k p).

  (** Contributions held by fibers that are not Active. *)
  Definition unpublished (γ : State) (k : K) (p : nat) : list Entry :=
    flat_map ent (map fst (items K_eq_dec CS γ k p (hid CS γ))).

  Lemma replay_ent L (s0 s : St CS) : Replay (Σ := CS) L s0 s -> Permutation s (s0 ++ flat_map ent (map fst L)).
  Proof.
    induction 1 as [s|a t l s s1 g o s2 Hr R IH]; cbn; [rewrite app_nil_r; reflexivity|].
    rewrite IH; destruct a as [e|q x]; cbn in Hr; injection Hr as <- _ _; cbn; [|reflexivity].
    apply Permutation_middle.
  Qed.

  Lemma ent_perm (l l' : list (Op CS * nat)) : Permutation l l' ->
    Permutation (flat_map ent (map fst l)) (flat_map ent (map fst l')).
  Proof. intros P; apply Permutation_flat_map, Permutation_map, P. Qed.

  Lemma pubstate_perm (γ : State) k b s :
    PubState K_eq_dec CS γ k b s -> Permutation s (published γ k (pid CS b)).
  Proof.
    intros (s0 & L & Hi & _ & HP & R); unfold published, ini; rewrite Hi, <- pub_items.
    rewrite (replay_ent L s0 s R); apply Permutation_app_head, ent_perm, HP.
  Qed.

  (** The raw table is the published one and the unpublished rest. *)
  Theorem raw_split (γ : State) k b : SInvW γ -> binds CS γ k = Some b ->
    Permutation (bst CS b) (published γ k (pid CS b) ++ unpublished γ k (pid CS b)).
  Proof.
    intros SI Hb; destruct (held_state K_eq_dec CS prog γ k b SI Hb) as (s0 & L & s & Hi & _ & HP & R & E).
    change (Permutation (bst CS b) s) in E.
    rewrite E, (replay_ent L s0 s R); unfold published, unpublished, ini; rewrite Hi, <- pub_items, <- app_assoc.
    apply Permutation_app_head; rewrite <- flat_map_app, <- map_app.
    apply ent_perm; rewrite HP; apply items_split.
  Qed.

  (** In a settled state nothing is unpublished, so every statement of
      the summary theorems about [resolve] holds of the published table. *)
  Theorem contrib_published_settled (γ : State) k b : SInvW γ -> settled CS prog γ -> binds CS γ k = Some b ->
    Permutation (bst CS b) (published γ k (pid CS b)) /\
    (forall q x, resolve (published γ k (pid CS b)) q x = resolve (bst CS b) q x).
  Proof.
    intros SI St Hb; destruct (published_settled K_eq_dec CS prog γ k b SI St Hb) as (s & HP & E).
    assert (P : Permutation (bst CS b) (published γ k (pid CS b)))
      by (transitivity s; [exact E | exact (pubstate_perm γ k b s HP)]).
    split; [exact P|]; intros q x; apply resolve_perm; symmetry; exact P.
  Qed.

  (** A load that has not committed, its failure and its undo do not
      change the published table of any key the fiber does not provide. *)
  Theorem contrib_loading_invisible (γ γ' : State) n k b :
    WF K_eq_dec CS prog γ -> Prov CS prog γ ->
    (forall f, fibers CS γ n = Some f -> is_active CS (life CS f) = false) -> OwnRun K_eq_dec CS prog n γ γ' ->
    binds CS γ k = Some b -> owner CS b <> n ->
    exists b', binds CS γ' k = Some b' /\ pid CS b' = pid CS b /\ owner CS b' = owner CS b /\
      published γ' k (pid CS b') = published γ k (pid CS b).
  Proof.
    intros W PV NA R Hb Ho.
    destruct (loading_invisible K_eq_dec CS prog γ γ' n W PV NA R) as (_ & B & _).
    destruct (B k b Hb Ho) as (b' & Hb' & Ep & Eo & E1 & E2).
    exists b'; do 3 (split; [assumption|]); rewrite Ep; unfold published, ini; rewrite E2, <- !pub_items, E1; reflexivity.
  Qed.

  (** ** Seen by a reader: also its own unpublished contributions *)
  Definition seen (γ : State) (k : K) (p : nat) (q : Tag) : list Entry :=
    published γ k p ++ filter (fun e => teqb Tag tag_eq_dec (etag Tag Name V e) q) (unpublished γ k p).

  (** So a private name reads exactly as it does from the raw table. *)
  Theorem seen_private (γ : State) k b q x : SInvW γ -> binds CS γ k = Some b -> public x = false ->
    resolve (seen γ k (pid CS b) q) q x = resolve (bst CS b) q x.
  Proof.
    intros SI Hb Hx; rewrite (resolve_perm _ _ q x (raw_split γ k b SI Hb)).
    apply (private_isolated Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio _ _ q x Hx).
    unfold seen; rewrite !filter_app; f_equal.
    set (f := fun e : Entry => _); induction (unpublished γ k (pid CS b)) as [|e l IH]; cbn; [reflexivity|].
    destruct (f e) eqn:E; cbn; [rewrite E, IH|]; auto.
  Qed.

  (** ** After a rewind that never resumes *)
  Section Rw.
    Variable drop : C -> list K -> C.
    Hypothesis Hdeps : forall c ks, deps CS (prog (drop c ks)) = kdrop K_eq_dec ks (deps CS (prog c)).
    Hypothesis Hprovs : forall c ks, provs CS (prog (drop c ks)) = provs CS (prog c).
    Hypothesis Hbody : forall c ks, body CS (prog (drop c ks)) = body CS (prog c).
    Variable rank : C -> nat.
    Hypothesis Hrank : forall c c', Above CS prog c c' -> rank c < rank c'.
    Hypothesis NoSpawn : forall c c', ~ SpawnIn CS c' (body CS (prog c)).
    Hypothesis Total : forall c k, In k (provs CS (prog c)) -> AllDoneProv CS k (body CS (prog c)).
    Hypothesis HG : forall k a b, Recovery.CoPair CS prog k a b -> vmeet a b.

    Theorem contrib_rewind_published (γ0 γ1 γ2 : State) ph1 k b1 b2 :
      PInv K_eq_dec CS prog γ0 -> NoSpawnInv CS γ0 ->
      ERun K_eq_dec CS prog drop false γ0 (fun _ => PRun) γ1 ph1 -> Stalled K_eq_dec CS prog drop γ1 ph1 ->
      LRun K_eq_dec CS prog γ0 γ2 -> quiet K_eq_dec CS prog γ2 ->
      NoFailed CS γ1 -> NoFailed CS γ2 ->
      binds CS γ1 k = Some b1 -> binds CS γ2 k = Some b2 ->
      Permutation (published γ1 k (pid CS b1)) (bst CS b2) /\
      Permutation (published γ1 k (pid CS b1)) (published γ2 k (pid CS b2)) /\
      (forall q x, resolve (published γ1 k (pid CS b1)) q x = resolve (published γ2 k (pid CS b2)) q x).
    Proof.
      intros P0 NS0 R1 St R2 Q2 NF1 NF2 H1 H2.
      destruct (rewind_published K_eq_dec CS prog drop Hdeps Hprovs Hbody vmeet
                  (vmeet_hyps Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio)
                  rank Hrank NoSpawn Total HG γ0 γ1 γ2 ph1 P0 NS0 R1 St R2 Q2 NF1 NF2) as (_ & _ & _ & S).
      destruct (S k b1 b2 H1 H2) as (s1 & s2 & HP1 & HP2 & E & E2).
      apply pubstate_perm in HP1, HP2.
      change (Permutation s1 s2) in E; change (Permutation (bst CS b2) s2) in E2.
      assert (P : Permutation (published γ1 k (pid CS b1)) (published γ2 k (pid CS b2)))
        by (rewrite <- HP1, <- HP2; exact E).
      split; [rewrite <- HP1, E, E2; reflexivity|]; split; [exact P|].
      intros q x; apply resolve_perm, P.
    Qed.
  End Rw.
End PublishContrib.
