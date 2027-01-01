(** * A policy instead of pairwise checks

    Recovery and confluence ask that operations two components may perform
    at one key be independent ([Summary.Covers]). That is a condition on
    pairs of components: a new plugin has to be checked against every one
    already there. With a policy on each key it splits into two parts that
    never meet:

    - the service's author checks the operations the policy allows
      against each other, once ([RevPolicy], [ConfPolicy]);
    - each component is checked against the policy, alone ([InPolicy]).

    A policy is a pair: [A k], what components that do not provide [k] may
    do at it ([KeyPolicy]), and [B k], what its provider may. Two
    operations of [B k] need not be independent: two fibers never provide
    one key at a time, and [Recovery.CoPair] leaves such pairs out.

    - [policy_covers]: a table in the policy is covered by [Meet].
    - [policy_recovery], [policy_confluence], [policy_static]: the summary
      theorem's two tiers from the split hypotheses.
    - [policy_open_confluence], [policy_link]: the same for the components
      installed, whatever the rest of the table does; adding components
      asks of the new ones only that they be in the policy and sit right
      in the rank ([OpenWorld.Compat] without its pairs).

    See docs/properties/INTEGRITY.md §4. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence SpawnConf Dynamic Compose Summary ProvCheck CatalogExtension
  Integrity KeyPolicy OpenWorld.
Import ListNotations.

Section PolicyMeet.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service).

  Variables A B : K -> Op Σ -> Prop.

  (** The operations the policy allows somebody, and the pairs two
      components in the policy may bring together at one key. *)
  Definition Allowed (a : Op Σ) : Prop := exists k, A k a \/ B k a.

  Definition Meet (a b : Op Σ) : Prop :=
    exists k, (A k a /\ A k b) \/ (A k a /\ B k b) \/ (B k a /\ A k b).

  (** ** What the service's author checks *)
  Definition RevPolicy : Prop :=
    (forall a t, Allowed a -> WellBehaved (Σ := Σ) a t) /\
    (forall a b ta tb, Meet a b -> ta <> tb -> RevertIndep (Σ := Σ) a ta b tb).

  Record ConfPolicy : Prop := {
    cp_wb : forall a t, Allowed a -> WellBehaved (Σ := Σ) a t;
    cp_ui : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
      Allowed a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) ->
      fun_eq (Σ := Σ) g1 g2;
    cp_ti : forall (a : Op Σ) (t t' : nat) (s : St Σ),
      Allowed a ->
      match run a t s, run a t' s with
      | None, None => True
      | Some (s1, _, o1), Some (s2, _, o2) => s1 ≃ s2 /\ o1 = o2
      | _, _ => False
      end;
    cp_ri : RevAfter Σ Meet;
    cp_com : ComG Σ Meet }.

  (** ** What each component's author checks *)
  Section Table.
    Context {C : Type} (prog : C -> @Component K Σ C).

    Definition InPolicy (c : C) : Prop :=
      forall k a, OpAt Σ k a (body Σ (prog c)) ->
        if kmem K_eq_dec k (provs Σ (prog c)) then B k a else A k a.

    Lemma inpolicy_policed c : InPolicy c -> Policed K_eq_dec Σ prog A c.
    Proof. intros H k a Ha Hk; specialize (H k a Ha); rewrite Hk in H; exact H. Qed.

    Lemma kmem_in k l : kmem K_eq_dec k l = true -> In k l.
    Proof.
      unfold kmem, keqb; intros H; apply existsb_exists in H as (x & Hx & E).
      destruct (K_eq_dec k x) as [->|]; [exact Hx | discriminate].
    Qed.

    Hypothesis HP : forall c, InPolicy c.

    Theorem policy_covers : Covers Σ prog Meet.
    Proof.
      intros k a b (c & c' & Ha & Hb & D); exists k.
      pose proof (HP c k a Ha) as Pa; pose proof (HP c' k b Hb) as Pb.
      destruct (kmem K_eq_dec k (provs Σ (prog c))) eqn:E;
        destruct (kmem K_eq_dec k (provs Σ (prog c'))) eqn:E'; auto.
      exfalso; exact (D k (kmem_in k _ E) (kmem_in k _ E')).
    Qed.

    Lemma policy_used a : OpUsed Σ prog a -> Allowed a.
    Proof.
      intros (c & k & H); exists k; specialize (HP c k a H).
      destruct (kmem K_eq_dec k (provs Σ (prog c))); auto.
    Qed.

    Lemma policy_revertible : RevPolicy -> RevertibleU Σ prog Meet.
    Proof. intros [W R]; split; [intros a t U; exact (W a t (policy_used a U)) | exact R]. Qed.

    Lemma policy_confhyps : ConfPolicy -> ConfHypsU Σ prog Meet.
    Proof.
      intros [W UI TI RI CO]; constructor; [| | |exact RI|exact CO].
      - intros a t U; exact (W a t (policy_used a U)).
      - intros a t s1 s2 s1' s2' g1 g2 o1 o2 U; exact (UI a t s1 s2 s1' s2' g1 g2 o1 o2 (policy_used a U)).
      - intros a t t' s U; exact (TI a t t' s (policy_used a U)).
    Qed.

    (** Uninstalling a plugin leaves what the others alone produce. *)
    Theorem policy_recovery n ls (γ : @State K Σ C) σ :
      RevPolicy ->
      shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
      match fibers Σ γ n with Some f => is_installed Σ (life Σ f) = false | None => True end ->
      forall k, match binds Σ γ k, σ k with
                | Some b, Some s => bst Σ b ≃ s
                | None, None => True
                | _, _ => False
                end.
    Proof.
      intros H; exact (summary_recovery K_eq_dec Σ prog Meet n ls γ σ (policy_revertible H) policy_covers).
    Qed.

    Theorem policy_confluence rank ins (γ1 γ2 : @State K Σ C) rs1 rs2 :
      ConfPolicy -> RankInc Σ prog rank ->
      DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ1 rs1 ->
      DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ2 rs2 ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      AgreeL Σ (slab rs1 ins) (slab rs2 ins) γ1 γ2.
    Proof.
      intros H; exact (summary_confluence K_eq_dec Σ prog Meet rank ins γ1 γ2 rs1 rs2
                         (policy_confhyps H) policy_covers).
    Qed.

    Theorem policy_static rank ins (γ γs : @State K Σ C) rs rss :
      ConfPolicy -> RankInc Σ prog rank ->
      DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ rs ->
      DRun K_eq_dec Σ prog (@init K Σ C) [] (map IIns (scomps ins)) γs rss ->
      quiet K_eq_dec Σ prog γ -> quiet K_eq_dec Σ prog γs -> NoFailed Σ γ -> NoFailed Σ γs ->
      AgreeL Σ (slab rs ins) (slab rss (map IIns (scomps ins))) γ γs.
    Proof.
      intros H; exact (summary_static K_eq_dec Σ prog Meet rank ins γ γs rs rss
                         (policy_confhyps H) policy_covers).
    Qed.
  End Table.

  (** ** Installed components only *)
  Section Open.
    Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
    Context (prog : C -> @Component K Σ C).

    (** What is asked of the components installed: each in the policy, and
        a rank along [Above] among them. *)
    Record PolicyIn (L : list C) (rank : C -> nat) : Prop := {
      pi_pol : forall c, In c L -> InPolicy prog c;
      pi_rank : forall c c', In c L -> In c' L -> Above Σ prog c c' -> rank c < rank c' }.

    Theorem policy_open_confluence L rank ins (γ1 γ2 : @State K Σ C) rs1 rs2 :
      ConfPolicy -> PolicyIn L rank -> SpawnClosed Σ prog L ->
      (forall c, In c (icomps ins) -> In c L) ->
      DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ1 rs1 ->
      DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ2 rs2 ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      AgreeL Σ (slab rs1 ins) (slab rs2 ins) γ1 γ2.
    Proof.
      intros H [HP HR] Hcl Hi D1 D2 Q1 Q2 N1 N2.
      destruct (drun_L K_eq_dec Σ C_eq_dec prog L Hcl _ _ _ _ _ D1 (catalog_state_init Σ _) Hi) as [D1' C1].
      destruct (drun_L K_eq_dec Σ C_eq_dec prog L Hcl _ _ _ _ _ D2 (catalog_state_init Σ _) Hi) as [D2' C2].
      assert (HPL : forall c, InPolicy (progL Σ C_eq_dec prog L) c).
      { intros c; unfold InPolicy, progL; destruct (in_dec C_eq_dec c L) as [Hc|Hc]; [exact (HP c Hc)|].
        intros k a Ho; inversion Ho. }
      assert (HRL : RankInc Σ (progL Σ C_eq_dec prog L) rank).
      { intros c c' HA; destruct (above_L Σ C_eq_dec prog L Hcl c c' HA) as (Hc & Hc' & HA').
        exact (HR c c' Hc Hc' HA'). }
      exact (policy_confluence (progL Σ C_eq_dec prog L) HPL rank ins γ1 γ2 rs1 rs2 H HRL D1' D2'
               (quiet_L K_eq_dec Σ C_eq_dec prog L Hcl γ1 C1 Q1)
               (quiet_L K_eq_dec Σ C_eq_dec prog L Hcl γ2 C2 Q2) N1 N2).
    Qed.

    (** Adding [P] to [S]: nothing is asked of a pair of operations. *)
    Theorem policy_link S P rS RS rP :
      PolicyIn S rS -> (forall c, In c S -> rS c <= RS) -> PolicyIn P rP ->
      (forall c c', In c P -> ~ In c S -> In c' S -> ~ Above Σ prog c c') ->
      PolicyIn (S ++ P) (link_rank C_eq_dec S rS RS rP).
    Proof.
      intros [PS HS] Hb [PP HP] Hbelow; constructor.
      - intros c Hc; apply in_app_or in Hc as [Hc|Hc]; auto.
      - intros c c' Hc Hc' HA; unfold link_rank.
        destruct (in_dec C_eq_dec c S) as [Hs|Hs], (in_dec C_eq_dec c' S) as [Hs'|Hs'].
        + exact (HS c c' Hs Hs' HA).
        + pose proof (Hb c Hs); lia.
        + apply in_app_or in Hc as [Hc|Hc]; [contradiction|].
          exfalso; exact (Hbelow c c' Hc Hs Hs' HA).
        + apply in_app_or in Hc as [Hc|Hc]; [contradiction|].
          apply in_app_or in Hc' as [Hc'|Hc']; [contradiction|].
          pose proof (HP c c' Hc Hc' HA); lia.
    Qed.
  End Open.
End PolicyMeet.
