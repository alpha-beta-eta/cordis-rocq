(** * Recovery exactness for a group of fibers

    [Recovery.v] fixes one fiber [n] and shows that, once [n] holds no
    pending operation, the real store agrees with a shadow store that
    skipped [n]'s operations and undos. Here a decidable group [inN] of
    fibers takes the place of [n]: once no fiber of the group holds a
    pending operation (for instance, the whole group has unloaded), the
    real store agrees with a shadow store that skipped every operation and
    undo of every fiber in the group. Unloading a group of plugins, one
    fiber at a time and interleaved with anything else, withdraws their
    contribution and nothing else.

    The invariant: for every key, the pending inverses of the group's
    fibers on that binding, in some interleaving that keeps each fiber's
    own order (last in, first out), take the real state to the shadow
    state. Interleavings are lists tagged with the fiber; a fiber's own
    order is the list filtered by its tag ([Tagged]). A fiber of the group
    adds its new inverse at the front; an undo of a fiber of the group
    removes that fiber's first inverse, which is moved to the front past
    inverses of other fibers. Moving past them is where independence is
    used, exactly as in [Recovery.v] (inverses of distinct fibers at one
    key commute, [pend_commute]). The hypotheses are those of
    [Recovery.v], with nothing added. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Summary.
Import ListNotations.

Section Group.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation Prov := (Prov Σ prog).
  Local Notation pacc := (pacc Σ).
  Local Notation pend_list := (pend_list K_eq_dec Σ).
  Local Notation apply_all := (apply_all Σ).
  Local Notation Store := (@Store K Σ).
  Local Notation supd := (supd K_eq_dec Σ).
  Local Notation Event := (@Event K Σ).

  (** ** Interleavings *)
  Definition tag (m : nat) (G : list (nat * (S -> S))) : list (S -> S) :=
    map snd (filter (fun e => Nat.eqb (fst e) m) G).

  Definition Tagged (B : nat -> list (S -> S)) (G : list (nat * (S -> S))) : Prop :=
    forall m, tag m G = B m.

  Lemma tagged_ext B B' G : (forall m, B m = B' m) -> Tagged B G -> Tagged B' G.
  Proof. intros E H m; rewrite <- E; exact (H m). Qed.

  Lemma tagged_in B G m g : Tagged B G -> In (m, g) G -> In g (B m).
  Proof.
    intros H Hin; rewrite <- (H m); unfold tag.
    apply in_map_iff; exists (m, g); split; [reflexivity|].
    apply filter_In; split; [exact Hin | apply Nat.eqb_refl].
  Qed.

  Lemma tagged_nil B G : (forall m, B m = []) -> Tagged B G -> G = [].
  Proof.
    intros E H; destruct G as [|[m g] G]; [reflexivity|].
    pose proof (tagged_in B _ m g H (or_introl eq_refl)) as Hin; rewrite E in Hin; destruct Hin.
  Qed.

  Lemma tagged_cons B G x g :
    Tagged B G -> Tagged (fun m => if Nat.eqb m x then g :: B m else B m) ((x, g) :: G).
  Proof.
    intros H m; unfold tag; cbn [filter fst].
    rewrite (Nat.eqb_sym x m).
    destruct (Nat.eqb m x); cbn [map snd]; f_equal; exact (H m).
  Qed.

  Lemma tagged_split B G x h B' :
    Tagged B G -> B x = h :: B' ->
    exists pre post, G = pre ++ (x, h) :: post /\ (forall e, In e pre -> fst e <> x) /\
      Tagged (fun m => if Nat.eqb m x then B' else B m) (pre ++ post).
  Proof.
    revert B; induction G as [|[y g] G IH]; intros B H E.
    - specialize (H x); unfold tag in H; cbn in H; rewrite E in H; discriminate.
    - destruct (Nat.eqb_spec y x) as [->|Hyx].
      + pose proof (H x) as Hx; unfold tag in Hx; cbn [filter fst] in Hx.
        rewrite Nat.eqb_refl in Hx; cbn [map snd] in Hx; rewrite E in Hx.
        injection Hx as -> Ht.
        exists [], G; split; [reflexivity|]; split; [intros _ []|].
        intros m; cbn [app].
        destruct (Nat.eqb_spec m x) as [->|Hmx]; [exact Ht|].
        rewrite <- (H m); unfold tag; cbn [filter fst].
        destruct (Nat.eqb_spec x m); [congruence | reflexivity].
      + set (B1 := fun m => if Nat.eqb m y then tl (B m) else B m).
        assert (H1 : Tagged B1 G).
        { intros m; unfold B1; rewrite <- (H m); unfold tag; cbn [filter fst].
          destruct (Nat.eqb_spec m y) as [->|Hmy]; [rewrite Nat.eqb_refl; reflexivity|].
          destruct (Nat.eqb_spec y m); [congruence | reflexivity]. }
        assert (E1 : B1 x = h :: B').
        { unfold B1; destruct (Nat.eqb_spec x y); [congruence | exact E]. }
        destruct (IH B1 H1 E1) as (pre & post & EG & Hpre & Ht).
        exists ((y, g) :: pre), post; split; [rewrite EG; reflexivity|]; split.
        * intros e [<-|Hin]; [exact Hyx | exact (Hpre e Hin)].
        * intros m; specialize (Ht m); unfold tag in Ht |- *; cbn [app filter fst].
          destruct (Nat.eqb_spec y m) as [<-|Hym].
          -- cbn [map snd]; rewrite Ht; unfold B1.
             destruct (Nat.eqb_spec y x); [congruence|]; rewrite Nat.eqb_refl.
             pose proof (H y) as Hy; unfold tag in Hy; cbn [filter fst] in Hy.
             rewrite Nat.eqb_refl in Hy; cbn [map snd] in Hy; rewrite <- Hy; reflexivity.
          -- rewrite Ht; unfold B1.
             destruct (Nat.eqb_spec m x); [reflexivity|].
             destruct (Nat.eqb_spec m y); [congruence | reflexivity].
  Qed.

  Lemma apply_all_app (l1 l2 : list (S -> S)) s :
    apply_all (l1 ++ l2) s = apply_all l2 (apply_all l1 s).
  Proof. revert s; induction l1 as [|g l1 IH]; intros s; cbn; [reflexivity | apply IH]. Qed.
  (** ** The shadow store and the invariant *)
  Local Notation owner := (owner Σ).

  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis Hind : forall k a b ta tb, CoPair Σ prog k a b -> ta <> tb ->
    RevertIndep (Σ := Σ) a ta b tb.

  (** The group. *)
  Variable inN : nat -> bool.

  (** The shadow skips the group's operations and undos. *)
  Definition shadowN (e : Event) (σ : Store) : Store :=
    match e with
    | EvNone _ => σ
    | EvOp _ m k a t =>
        if inN m then σ
        else supd σ k (match σ k with
                       | Some s => match run a t s with
                                   | Some (s', _, _) => Some s'
                                   | None => Some s
                                   end
                       | None => None
                       end)
    | EvInv _ m k g => if inN m then σ else supd σ k (option_map g (σ k))
    | EvCreate _ k s => supd σ k (Some s)
    | EvRemove _ k => supd σ k None
    end.

  (** A group fiber's pending inverses on the binding [(k, p)]. *)
  Definition blk (γ : State) (k : K) (p : nat) (m : nat) : list (S -> S) :=
    if inN m then pend_list k p (pacc γ m) else [].

  Definition RN (γ : State) (σ : Store) : Prop :=
    forall k, match binds γ k, σ k with
              | None, None => True
              | Some b, Some s =>
                  exists G, Tagged (blk γ k (pid b)) G /\ apply_all (map snd G) (bst b) ≃ s
              | _, _ => False
              end.

  Lemma tagged_good (γ : State) k p G m g :
    Tagged (blk γ k p) G -> In (m, g) G -> inN m = true /\ In g (pend_list k p (pacc γ m)).
  Proof.
    intros HT Hin; pose proof (tagged_in _ G m g HT Hin) as H; unfold blk in H.
    destruct (inN m); [split; [reflexivity | exact H] | destruct H].
  Qed.

  Lemma tagged_respects (γ : State) k p G :
    Prov γ -> Tagged (blk γ k p) G -> forall g, In g (map snd G) -> respects (Σ := Σ) g.
  Proof.
    intros PV HT g Hin; apply in_map_iff in Hin as [[m g0] [<- Hin]]; cbn [snd].
    destruct (tagged_good γ k p G m g0 HT Hin) as [_ H].
    exact (pend_respects K_eq_dec Σ prog Hwb m γ k p g0 PV H).
  Qed.

  Lemma RN_transfer (γ γ' : State) σ :
    (forall k, binds γ' k = binds γ k) ->
    (forall k b m, binds γ k = Some b ->
       pend_list k (pid b) (pacc γ' m) = pend_list k (pid b) (pacc γ m)) ->
    RN γ σ -> RN γ' σ.
  Proof.
    intros Hb Hp HR k; specialize (HR k); rewrite Hb.
    destruct (binds γ k) as [b|] eqn:Ek; [|exact HR].
    destruct (σ k); [|exact HR].
    destruct HR as (G & HT & HA); exists G; split; [|exact HA].
    eapply tagged_ext; [|exact HT]; intros m; unfold blk; rewrite (Hp k b m Ek); reflexivity.
  Qed.

  Lemma RN_transfer_all (γ γ' : State) σ :
    (forall k, binds γ' k = binds γ k) ->
    (forall m k p, pend_list k p (pacc γ' m) = pend_list k p (pacc γ m)) ->
    RN γ σ -> RN γ' σ.
  Proof. intros Hb Hp; apply RN_transfer; [exact Hb | intros k b m _; apply Hp]. Qed.

  Lemma RN_store_ext (γ : State) σ σ' : (forall k, σ' k = σ k) -> RN γ σ -> RN γ σ'.
  Proof. intros E HR k; rewrite E; exact (HR k). Qed.

  (** At a key other than [k], an operation item on [k] adds no pending
      inverse. *)
  Lemma blk_other (γ γ' : State) x k p t g acc' k' p' m :
    k' <> k -> pacc γ x = acc' ->
    (forall m, pacc γ' m = if Nat.eqb m x then UOp Σ k p t g :: acc' else pacc γ m) ->
    blk γ' k' p' m = blk γ k' p' m.
  Proof.
    intros Hne Hpx Hpc; unfold blk; rewrite Hpc.
    destruct (Nat.eqb_spec m x) as [->|_]; [|reflexivity].
    rewrite pend_list_uop_other by (left; exact (fun E => Hne (eq_sym E))).
    rewrite Hpx; reflexivity.
  Qed.

  (** ** A Loading step *)
  Lemma RN_load (γ : State) x f P acc w σ :
    WF γ -> Prov γ -> RN γ σ -> fibers γ x = Some f -> life f = Loading Σ P acc w ->
    RN (load_step K_eq_dec Σ prog γ x f P acc w) (shadowN (event_load K_eq_dec Σ prog γ x f P w) σ).
  Proof.
    intros W PV HR Hx Hl.
    assert (Hpx : pacc γ x = acc) by (unfold Recovery.pacc; rewrite Hx, Hl; reflexivity).
    assert (Hkeep : forall γ1 (l : Life),
              (forall k, binds γ1 k = binds γ k) -> fibers γ1 = fibers γ ->
              (forall k p, pend_list k p (acc_of l) = pend_list k p acc) ->
              RN (set_life Σ γ1 x f l) σ).
    { intros γ1 l Hb Hf Hp; apply (RN_transfer_all γ); [exact Hb | | exact HR].
      intros m; apply (pend_list_keep K_eq_dec Σ m γ γ1 x f l Hx);
        [unfold Recovery.pacc; rewrite Hf; reflexivity|].
      intros k p; rewrite Hp, Hl; reflexivity. }
    destruct P as [| |k a κ|k s P'|c P'].
    - cbn [load_step event_load shadowN]; apply Hkeep; reflexivity.
    - cbn [load_step event_load shadowN]; apply Hkeep; reflexivity.
    - (* an operation *)
      rewrite load_step_op; cbn [event_load].
      destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|] eqn:Hob.
      2: { cbn [shadowN]; apply Hkeep; reflexivity. }
      pose proof (op_binding_spec K_eq_dec Σ prog γ x f k w b Hob) as Hb.
      pose proof (HR k) as HRk; rewrite Hb in HRk.
      destruct (σ k) as [s0|] eqn:Hσk; [|contradiction].
      destruct HRk as (G & HT & HA).
      assert (Hres : respects (Σ := Σ) (apply_all (map snd G)))
        by exact (apply_all_respects Σ _ (tagged_respects γ k (pid b) G PV HT)).
      cbn [shadowN].
      destruct (inN x) eqn:Hxn.
      + (* a group fiber's operation: the shadow does not move *)
        destruct (run a (next γ) (bst b)) as [[[s' g] o]|] eqn:Hrun.
        2: { apply Hkeep; reflexivity. }
        match goal with |- RN ?γ' _ =>
          assert (Hbd : forall k0, binds γ' k0 = if keqb K_eq_dec k0 k
                    then Some (mkBinding Σ (pid b) (owner b) s') else binds γ k0) by reflexivity;
          assert (Hpc : forall m, pacc γ' m = if Nat.eqb m x
                    then UOp Σ k (pid b) (next γ) g :: acc else pacc γ m)
            by (intros m; rewrite pacc_set_life; reflexivity)
        end.
        intros k'; rewrite Hbd.
        destruct (keqb K_eq_dec k' k) eqn:Ek.
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
          rewrite Hσk; cbn [pid bst].
          exists ((x, g) :: G); split.
          -- eapply tagged_ext; [|exact (tagged_cons _ G x g HT)].
             intros m; unfold blk; rewrite Hpc.
             destruct (Nat.eqb_spec m x) as [->|_]; [|reflexivity].
             rewrite Hxn, pend_list_uop_same, Hpx; reflexivity.
          -- cbn [map snd fst apply_all].
             transitivity (apply_all (map snd G) (bst b)); [|exact HA].
             apply Hres; exact (wb_witness a (next γ) (Hwb a (next γ)) (bst b) s' g o Hrun).
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [|Hne]; [discriminate|].
          pose proof (HR k') as HRk'.
          destruct (binds γ k') as [b'|], (σ k'); try exact HRk'.
          destruct HRk' as (G' & HT' & HA'); exists G'; split; [|exact HA'].
          eapply tagged_ext; [|exact HT']; intros m.
          symmetry; exact (blk_other γ _ x k (pid b) (next γ) g acc k' (pid b') m Hne Hpx Hpc).
      + (* an operation outside the group *)
        assert (Hsh_all : forall g, In g (map snd G) ->
                  respects (Σ := Σ) g /\
                  forall y, shifted (Σ := Σ) g (run a (next γ) y) (run a (next γ) (g y))).
        { intros g Hin; apply in_map_iff in Hin as [[m g0] [<- Hin]]; cbn [snd].
          destruct (tagged_good γ k (pid b) G m g0 HT Hin) as [Hm Hin'].
          assert (Hxm : x <> m) by (intros ->; congruence).
          exact (pend_shift K_eq_dec Σ prog Hwb m γ x f k a κ acc w b W PV
                   (shift_ok_hind K_eq_dec Σ prog Hind m γ W PV) Hx Hl Hxm Hob g0 Hin'). }
        pose proof (shifted_all Σ a (next γ) (map snd G) Hsh_all (bst b)) as Hsh.
        pose proof (wb_respects a (next γ) (Hwb a (next γ)) _ _ HA) as Hr.
        rewrite Hσk.
        assert (Hblk : forall γ1 (l : Life), fibers γ1 = fibers γ ->
                  forall k0 p0 m, blk (set_life Σ γ1 x f l) k0 p0 m = blk γ k0 p0 m).
        { intros γ1 l E k0 p0 m; unfold blk; rewrite pacc_set_life.
          destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hxn; reflexivity|].
          unfold Recovery.pacc; rewrite E; reflexivity. }
        destruct (run a (next γ) (bst b)) as [[[s' h] o]|] eqn:Hrun.
        * destruct (run a (next γ) (apply_all (map snd G) (bst b))) as [[[x2 h2] o2]|];
            cbn in Hsh; [|contradiction].
          destruct Hsh as [Ex2 _].
          destruct (run a (next γ) s0) as [[[y h3] o3]|] eqn:Hy0; cbn in Hr; [|contradiction].
          destruct Hr as [Ey _].
          match goal with |- RN ?γ' _ =>
            assert (Hbd : forall k0, binds γ' k0 = if keqb K_eq_dec k0 k
                      then Some (mkBinding Σ (pid b) (owner b) s') else binds γ k0) by reflexivity;
            assert (Hb' : forall k0 p0 m, blk γ' k0 p0 m = blk γ k0 p0 m)
              by (apply Hblk; reflexivity)
          end.
          intros k'; rewrite Hbd; unfold Recovery.supd.
          destruct (keqb K_eq_dec k' k) eqn:Ek.
          -- unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
             cbn [pid bst]; exists G; split.
             ++ eapply tagged_ext; [|exact HT]; intros m; symmetry; apply Hb'.
             ++ transitivity x2; [symmetry; exact Ex2 | exact Ey].
          -- pose proof (HR k') as HRk'.
             destruct (binds γ k') as [b'|], (σ k'); try exact HRk'.
             destruct HRk' as (G' & HT' & HA'); exists G'; split; [|exact HA'].
             eapply tagged_ext; [|exact HT']; intros m; symmetry; apply Hb'.
        * destruct (run a (next γ) (apply_all (map snd G) (bst b))) as [[[x2 h2] o2]|];
            cbn in Hsh; [contradiction|].
          destruct (run a (next γ) s0) as [[[y h3] o3]|] eqn:Hy0; cbn in Hr; [contradiction|].
          apply (RN_store_ext _ σ).
          { intros k'; unfold Recovery.supd; destruct (keqb K_eq_dec k' k) eqn:Ek; [|reflexivity].
            unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate]; symmetry; exact Hσk. }
          apply Hkeep; reflexivity.
    - (* a provision *)
      cbn [load_step event_load].
      destruct (kmem K_eq_dec k (provs Σ (prog (Calculus.comp Σ f)))) eqn:Hk.
      2: { cbn [shadowN]; apply Hkeep; reflexivity. }
      destruct (binds γ k) as [b|] eqn:Hb.
      { cbn [shadowN]; apply Hkeep; reflexivity. }
      cbn [shadowN].
      match goal with |- RN ?γ' _ =>
        assert (Hpl : forall m k0 p0, pend_list k0 p0 (pacc γ' m) = pend_list k0 p0 (pacc γ m))
          by (intros m k0 p0; rewrite pacc_set_life; cbn [Calculus.acc_of];
              destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hpx|]; reflexivity);
        assert (Hbd : forall k0, binds γ' k0 =
                  if keqb K_eq_dec k0 k then Some (mkBinding Σ (next γ) x s) else binds γ k0)
          by reflexivity
      end.
      intros k'; rewrite Hbd; unfold Recovery.supd.
      destruct (keqb K_eq_dec k' k) eqn:Ek; cbn [pid bst].
      + exists []; split; [|reflexivity].
        intros m; unfold blk, tag; cbn; rewrite Hpl.
        unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
        rewrite (pend_fresh K_eq_dec Σ prog m γ k PV); destruct (inN m); reflexivity.
      + pose proof (HR k') as HRk'.
        destruct (binds γ k') as [b'|], (σ k'); try exact HRk'.
        destruct HRk' as (G' & HT' & HA'); exists G'; split; [|exact HA'].
        eapply tagged_ext; [|exact HT']; intros m; unfold blk; rewrite Hpl; reflexivity.
    - (* a spawn *)
      cbn [load_step event_load shadowN].
      destruct (conflict K_eq_dec Σ prog γ c); [apply Hkeep; reflexivity|].
      apply (RN_transfer_all γ); [intros; reflexivity | | exact HR].
      intros m k p; rewrite pacc_set_life.
      destruct (Nat.eqb_spec m x) as [->|Hmx]; [rewrite Hpx; reflexivity|].
      unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m (next γ)) as [->|_]; [|reflexivity].
      rewrite (fresh_none K_eq_dec Σ prog γ W); reflexivity.
  Qed.
  (** ** An undo step *)
  Lemma RN_undo (γ γ' : State) x f u acc w z σ :
    WF γ -> Prov γ -> RN γ σ -> fibers γ x = Some f ->
    life f = Unloading Σ (u :: acc) w z -> held Σ γ x (u :: acc) = false ->
    undo_step K_eq_dec Σ γ x f u acc w z = Some γ' ->
    RN γ' (shadowN (event_undo Σ γ x u) σ).
  Proof.
    intros W PV HR Hx Hl Hh H.
    assert (Hpx : pacc γ x = u :: acc) by (unfold Recovery.pacc; rewrite Hx, Hl; reflexivity).
    assert (Hpc : forall γ1, fibers γ1 = fibers γ -> forall m,
              pacc (set_life Σ γ1 x f (Unloading Σ acc w z)) m
              = if Nat.eqb m x then acc else pacc γ m).
    { intros γ1 E m; rewrite pacc_set_life; destruct (Nat.eqb m x); [reflexivity|].
      unfold Recovery.pacc; rewrite E; reflexivity. }
    assert (Hpop : forall γ1, fibers γ1 = fibers γ -> (forall k, binds γ1 k = binds γ k) ->
              (forall k b, binds γ k = Some b ->
                 pend_list k (pid b) (u :: acc) = pend_list k (pid b) acc) ->
              RN (set_life Σ γ1 x f (Unloading Σ acc w z)) σ).
    { intros γ1 Ef Eb Hu; apply (RN_transfer γ); [exact Eb | | exact HR].
      intros k b m Hb; rewrite (Hpc γ1 Ef m).
      destruct (Nat.eqb_spec m x) as [->|_]; [|reflexivity].
      rewrite Hpx; symmetry; exact (Hu k b Hb). }
    destruct u as [k p t g|k p|m0]; cbn [undo_step event_undo] in *.
    - destruct (binds γ k) as [b|] eqn:Hb.
      2: { injection H as <-; cbn [shadowN].
           apply Hpop; [reflexivity | reflexivity|].
           intros k0 b0 Hb0; apply pend_list_uop_other; left; congruence. }
      destruct (Nat.eqb_spec (pid b) p) as [Hp|Hp].
      2: { injection H as <-; cbn [shadowN].
           apply Hpop; [reflexivity | reflexivity|].
           intros k0 b0 Hb0; apply pend_list_uop_other.
           destruct (K_eq_dec k k0) as [->|Hne]; [right; congruence | left; exact Hne]. }
      subst p; injection H as <-.
      pose proof (HR k) as HRk; rewrite Hb in HRk.
      destruct (σ k) as [s0|] eqn:Hσk; [|contradiction].
      destruct HRk as (G & HT & HA).
      match goal with |- RN ?γ' _ => set (γ1 := γ') end.
      match goal with |- RN ?γ' _ =>
        assert (Hbd : forall k0, binds γ' k0 = if keqb K_eq_dec k0 k
                  then Some (mkBinding Σ (pid b) (owner b) (g (bst b))) else binds γ k0)
          by reflexivity;
        assert (Hpc' : forall m, pacc γ' m = if Nat.eqb m x then acc else pacc γ m)
          by (apply Hpc; reflexivity)
      end.
      assert (Hother : forall k' p' m, k' <> k -> blk γ1 k' p' m = blk γ k' p' m)
        by (intros k' p' m Hne; symmetry; apply (blk_other _ γ x k (pid b) t g acc k' p' m Hne);
            [rewrite Hpc', Nat.eqb_refl; reflexivity
            | intros m'; rewrite Hpc'; destruct (Nat.eqb_spec m' x) as [->|_]; [exact Hpx | reflexivity]]).
      assert (Hrest : forall k', k' <> k ->
                match binds γ k', σ k' with
                | None, None => True
                | Some b0, Some s =>
                    exists G0, Tagged (blk γ1 k' (pid b0)) G0 /\ apply_all (map snd G0) (bst b0) ≃ s
                | _, _ => False
                end).
      { intros k' Hne; pose proof (HR k') as HRk'.
        destruct (binds γ k') as [b'|], (σ k'); try exact HRk'.
        destruct HRk' as (G' & HT' & HA'); exists G'; split; [|exact HA'].
        eapply tagged_ext; [|exact HT']; intros m; symmetry; exact (Hother k' (pid b') m Hne). }
      assert (Hgr : respects (Σ := Σ) g) by exact (undo_inv_respects Σ prog Hwb γ x f k (pid b) t g acc w z PV Hx Hl).
      cbn [shadowN].
      destruct (inN x) eqn:Hxn.
      + (* a group fiber's undo: its first inverse is moved to the front *)
        assert (Ex : blk γ k (pid b) x = g :: pend_list k (pid b) acc)
          by (unfold blk; rewrite Hxn, Hpx, pend_list_uop_same; reflexivity).
        destruct (tagged_split _ G x g _ HT Ex) as (pre & post & EG & Hpre & Ht).
        intros k'; rewrite Hbd.
        destruct (keqb K_eq_dec k' k) eqn:Ek.
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
          rewrite Hσk; cbn [pid bst].
          exists (pre ++ post); split.
          -- eapply tagged_ext; [|exact Ht]; intros m; unfold blk; rewrite Hpc'.
             destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hxn|]; reflexivity.
          -- rewrite EG, map_app in HA; rewrite map_app.
             rewrite apply_all_app in HA |- *; cbn [map snd apply_all] in HA.
             transitivity (apply_all (map snd post) (g (apply_all (map snd pre) (bst b)))); [|exact HA].
             apply (apply_all_respects Σ).
             { intros g' Hin; apply (tagged_respects γ k (pid b) G PV HT).
               rewrite EG, map_app; apply in_or_app; right; right; exact Hin. }
             apply commute_all.
             intros g' Hin; apply in_map_iff in Hin as [[m g0] [<- Hin]]; cbn [snd].
             assert (Hxm : x <> m) by exact (fun E => Hpre (m, g0) Hin (eq_sym E)).
             assert (HinG : In (m, g0) G) by (rewrite EG; apply in_or_app; left; exact Hin).
             destruct (tagged_good γ k (pid b) G m g0 HT HinG) as [_ Hin'].
             exact (pend_commute K_eq_dec Σ prog Hwb m γ x f k (pid b) t g acc w z W PV
                      (comm_ok_hind K_eq_dec Σ prog Hind m γ W) Hx Hl Hxm Hh
                      (ex_intro _ b (conj Hb eq_refl)) g0 Hin').
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [|Hne]; [discriminate|].
          exact (Hrest k' Hne).
      + (* an undo outside the group *)
        intros k'; rewrite Hbd; unfold Recovery.supd.
        destruct (keqb K_eq_dec k' k) eqn:Ek.
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
          rewrite Hσk; cbn [pid bst option_map].
          exists G; split.
          -- eapply tagged_ext; [|exact HT]; intros m; unfold blk; rewrite Hpc'.
             destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hxn|]; reflexivity.
          -- transitivity (g (apply_all (map snd G) (bst b))); [|exact (Hgr _ _ HA)].
             apply commute_all.
             intros g' Hin; apply in_map_iff in Hin as [[m g0] [<- Hin]]; cbn [snd].
             destruct (tagged_good γ k (pid b) G m g0 HT Hin) as [Hm Hin'].
             assert (Hxm : x <> m) by (intros ->; congruence).
             exact (pend_commute K_eq_dec Σ prog Hwb m γ x f k (pid b) t g acc w z W PV
                      (comm_ok_hind K_eq_dec Σ prog Hind m γ W) Hx Hl Hxm Hh
                      (ex_intro _ b (conj Hb eq_refl)) g0 Hin').
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [|Hne]; [discriminate|].
          exact (Hrest k' Hne).
    - destruct (relied Σ γ x p) eqn:Hr; [discriminate|].
      destruct (binds γ k) as [b|] eqn:Hb.
      2: { injection H as <-; cbn [shadowN].
           apply Hpop; [reflexivity | reflexivity | reflexivity]. }
      destruct (Nat.eqb_spec (pid b) p) as [Hp|Hp].
      2: { injection H as <-; cbn [shadowN].
           apply Hpop; [reflexivity | reflexivity | reflexivity]. }
      injection H as <-; cbn [shadowN].
      match goal with |- RN ?γ' _ =>
        assert (Hbd : forall k0, binds γ' k0 = if keqb K_eq_dec k0 k then None else binds γ k0)
          by reflexivity;
        assert (Hpc' : forall m, pacc γ' m = if Nat.eqb m x then acc else pacc γ m)
          by (apply Hpc; reflexivity)
      end.
      intros k'; rewrite Hbd; unfold Recovery.supd.
      destruct (keqb K_eq_dec k' k) eqn:Ek; [exact I|].
      pose proof (HR k') as HRk'.
      destruct (binds γ k') as [b'|], (σ k'); try exact HRk'.
      destruct HRk' as (G' & HT' & HA'); exists G'; split; [|exact HA'].
      eapply tagged_ext; [|exact HT']; intros m; unfold blk; rewrite Hpc'.
      destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hpx|]; reflexivity.
    - destruct (fibers γ m0); [discriminate|].
      injection H as <-; cbn [shadowN].
      apply Hpop; [reflexivity | reflexivity | reflexivity].
  Qed.
  (** ** Every step preserves the invariant *)
  Theorem RN_step (γ γ' : State) ℓ σ :
    WF γ -> Prov γ -> RN γ σ -> step γ ℓ = Some γ' ->
    RN γ' (shadowN (event K_eq_dec Σ prog γ ℓ) σ).
  Proof.
    intros W PV HR H.
    assert (Keep : forall γ1 x f (l : Life),
              fibers γ x = Some f -> fibers γ1 = fibers γ ->
              (forall k, binds γ1 k = binds γ k) -> acc_of l = acc_of (life f) ->
              RN (set_life Σ γ1 x f l) σ).
    { intros γ1 x f l Hx Ef Eb Ea; apply (RN_transfer_all γ); [exact Eb | | exact HR].
      intros m; apply (pend_list_keep K_eq_dec Σ m γ γ1 x f l Hx);
        [unfold Recovery.pacc; rewrite Ef; reflexivity|].
      intros; rewrite Ea; reflexivity. }
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x].
    - (* OInsert *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (RN_transfer_all γ); [intros; reflexivity | | exact HR].
      intros m k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m (next γ)) as [->|_]; [|reflexivity].
      rewrite (fresh_none K_eq_dec Σ prog γ W); reflexivity.
    - (* ODispose *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate]; injection H as <-.
      apply (RN_transfer_all γ); [intros; reflexivity | | exact HR].
      intros m k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hx|]; reflexivity.
    - (* OReset *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate; injection H as <-.
      apply Keep; auto; rewrite Hl; reflexivity.
    - (* LBegin *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (target Σ prog γ x); [|discriminate]; injection H as <-.
      apply Keep; auto; rewrite Hl; reflexivity.
    - (* LStep *)
      cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ x P w) eqn:Ht; [|discriminate].
      injection H as <-.
      rewrite (event_LStep K_eq_dec Σ prog γ x f P acc w Hx Hl Ht).
      apply RN_load; auto.
    - (* LDivert *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply Keep; auto; rewrite Hl; reflexivity.
    - (* LLeave *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply Keep; auto; rewrite Hl; reflexivity.
    - (* LUndo *)
      cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      rewrite (event_LUndo K_eq_dec Σ prog γ x f u acc w z Hx Hl).
      eapply RN_undo; eauto.
    - (* LRetireChild *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|[k p t g|k p|m0] acc] w z]; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      unheld H; destruct (Calculus.disposed Σ g); [discriminate|]; injection H as <-.
      apply (RN_transfer_all γ); [intros; reflexivity | | exact HR].
      intros m k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m m0) as [->|_]; [rewrite Hg|]; reflexivity.
    - (* LUnloaded *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      injection H as <-; apply Keep; auto; rewrite Hl; reflexivity.
    - (* LRemove *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z| | |] eqn:Hl; try discriminate.
      destruct (Calculus.disposed Σ f && negb (has_child Σ γ x)); [|discriminate].
      injection H as <-.
      apply (RN_transfer_all γ); [intros; reflexivity | | exact HR].
      intros m k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hx, Hl|]; reflexivity.
    - (* OReact *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (Calculus.comp Σ f))) i) as [c|]; [|discriminate].
      destruct (Calculus.disposed Σ f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (RN_transfer_all γ); [intros; reflexivity | | exact HR].
      intros m k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hx, Hl; reflexivity|].
      destruct (Nat.eqb_spec m (next γ)) as [->|_]; [|reflexivity].
      rewrite (fresh_none K_eq_dec Σ prog γ W); reflexivity.
    - (* ORestart *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (Calculus.disposed Σ f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|] eqn:Hl; try discriminate; injection H as <-;
      (apply Keep; auto; rewrite Hl; reflexivity).
  Qed.

  (** ** Executions *)
  Fixpoint shadowN_run (γ : State) (ls : list (@Label C)) (σ : Store)
    : option (State * Store) :=
    match ls with
    | [] => Some (γ, σ)
    | ℓ :: ls' =>
        match step γ ℓ with
        | Some γ' => shadowN_run γ' ls' (shadowN (event K_eq_dec Σ prog γ ℓ) σ)
        | None => None
        end
    end.

  Lemma shadowN_run_total (γ : State) ls σ γ' :
    run_labels K_eq_dec Σ prog γ ls = Some γ' ->
    exists σ', shadowN_run γ ls σ = Some (γ', σ').
  Proof.
    revert γ σ; induction ls as [|ℓ ls IH]; cbn; intros γ σ H.
    - injection H as <-; eauto.
    - destruct (step γ ℓ); [apply IH; exact H | discriminate].
  Qed.

  Theorem recoveryN (γ : State) ls σ γ' σ' :
    WF γ -> Prov γ -> RN γ σ -> shadowN_run γ ls σ = Some (γ', σ') ->
    WF γ' /\ Prov γ' /\ RN γ' σ'.
  Proof.
    revert γ σ; induction ls as [|ℓ ls IH]; cbn; intros γ σ W PV HR H.
    - injection H as <- <-; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      apply (IH γ1 _ (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs)
                (prov_step K_eq_dec Σ prog γ γ1 ℓ W PV Hs) (RN_step γ γ1 ℓ σ W PV HR Hs) H).
  Qed.

  (** ** Recovery exactness for the group

      Start where no fiber of the group holds a pending operation, run
      any execution, and end where again none does (for instance, every
      fiber of the group has unloaded, or never loaded). Then the real
      store agrees with the shadow store, which applied the operations
      and undos of every fiber outside the group and none of the
      group's. *)
  Definition no_pendingN (γ : State) : Prop :=
    forall m k p, inN m = true -> pend_list k p (pacc γ m) = [].

  Lemma RN_store (γ : State) : no_pendingN γ -> RN γ (store Σ γ).
  Proof.
    intros H k; unfold store; destruct (binds γ k) as [b|]; cbn; [|exact I].
    exists []; split; [|reflexivity].
    intros m; unfold tag, blk; cbn.
    destruct (inN m) eqn:Hm; [rewrite H by exact Hm|]; reflexivity.
  Qed.

  Theorem recoveryN_exact (γ0 : State) ls γ σ :
    WF γ0 -> Prov γ0 -> no_pendingN γ0 ->
    shadowN_run γ0 ls (store Σ γ0) = Some (γ, σ) -> no_pendingN γ ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros W PV H0 Hrun H1 k.
    destruct (recoveryN γ0 ls (store Σ γ0) γ σ W PV (RN_store γ0 H0) Hrun) as (_ & _ & HR).
    specialize (HR k).
    destruct (binds γ k) as [b|], (σ k); try exact HR.
    destruct HR as (G & HT & HA).
    rewrite (tagged_nil (blk γ k (pid b)) G) in HA; [exact HA | | exact HT].
    intros m; unfold blk; destruct (inN m) eqn:Hm; [apply H1; exact Hm | reflexivity].
  Qed.

  Lemma no_pendingN_inactive (γ : State) :
    (forall m, inN m = true ->
       match fibers γ m with Some f => is_installed Σ (life f) = false | None => True end) ->
    no_pendingN γ.
  Proof.
    intros H m k p Hm; specialize (H m Hm); unfold Recovery.pacc.
    destruct (fibers γ m) as [f|]; [|reflexivity].
    destruct (life f); cbn in H |- *; first [reflexivity | discriminate].
  Qed.

  (** From the initial state: whenever no fiber of the group is
      installed, the store is, up to ≃, what the fibers outside the group
      alone produce. *)
  Corollary recoveryN_from_init ls γ σ :
    shadowN_run (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    (forall m, inN m = true ->
       match fibers γ m with Some f => is_installed Σ (life f) = false | None => True end) ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros Hrun Hn.
    apply (recoveryN_exact (@init K Σ C) ls); auto.
    - exact (wf_init K_eq_dec Σ prog).
    - exact (prov_init Σ prog).
    - intros m k p _; reflexivity.
    - apply no_pendingN_inactive; exact Hn.
  Qed.
End Group.

(** ** In the terms of the summary theorem

    The revertible tier and the covering condition of [Summary.v] suffice,
    as for one fiber ([summary_recovery]). *)
Section GroupSummary.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Theorem summary_recovery_group G (inN : nat -> bool) ls (γ : @State K Σ C) σ :
    Revertible Σ G -> Covers Σ prog G ->
    shadowN_run K_eq_dec Σ prog inN (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    (forall m, inN m = true ->
       match fibers Σ γ m with Some f => is_installed Σ (life Σ f) = false | None => True end) ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros [Hwb Hri] HG.
    exact (recoveryN_from_init K_eq_dec Σ prog Hwb
             (fun k a b ta tb Cab Ht => Hri a b ta tb (HG k a b Cab) Ht) inN ls γ σ).
  Qed.
End GroupSummary.
