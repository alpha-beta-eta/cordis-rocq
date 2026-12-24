(** * The summary theorem's hypotheses across a replaced row (docs/properties/PROPERTIES.md, P1)

    [SubstSkip.v] relates the executions of two catalogs. Here: when one
    row is replaced by a related one ([CompS]), which hypotheses of the
    summary theorem ([Summary.v]) carry over to the new catalog, and what
    the new row must still check.

    - The rank: [Above] of the new catalog is contained in [Above] of the
      old ([above_back]). A spawn in the new body is a spawn in the old
      one ([spawnin_back]), since [ProgS] never skips a spawn. So the
      rank, and its bound, carry over unchanged.
    - [Bounded]: does not carry over (a body may take skipped steps the
      other does not, and [ProgS] puts no bound on how many: a skip under
      an operation may differ for every output), but nothing asks for it
      any more: termination holds for unbounded bodies (TermWF.v), so
      [Obligations] (a bounded rank) carries over as it is
      ([obligations_subst]) and the new row checks no bound for
      termination ([summary_live_subst]). Quiet-is-settled needs [Above]
      of the old catalog well-founded ([summary_settled_subst]),
      confluence the old rank ([rankinc_subst],
      [summary_confluence_subst]).
    - [TotalProv]: carries over for every provided key that is not solo
      ([adp_forth]): a paired provide is on both sides. A solo key may be
      provided on one side only, so the new row checks those itself
      ([totalprov_subst]). Confluence no longer asks [TotalProv]
      (Summary.v), so [summary_confluence_subst] does not either.
    - [Covers]: pairs between two rows that stay must be covered
      ([OldPairs]; [Covers] of the old catalog gives them,
      [covers_old]); pairs that involve the new row's operations are
      checked anew ([NewPairs], [covers_subst]). The pairs the replaced
      row formed are not needed. The new row's operations are other
      operations, and nothing relates them to the service relation [G].
      The rank (and [TotalProv], where wanted) is still asked of the replaced row: the
      new row's edges and provides are carried back through it
      ([above_back], [adp_forth]).
    - The service tiers ([Revertible], [ConfHyps]) speak of the service
      alone: nothing to carry.

    Two conditions on the output relation: every output of the new side
    is related to some output of the old ([OSurj]), and outputs exist
    ([Out Σ] inhabited). They let a path of the new body be traced back
    to a path of the old.

    [summary_live_subst], [summary_recovery_subst] and
    [summary_confluence_subst] put this together. [SubstConclude.v]
    carries two of the conclusions back instead, with no check on the new
    row. *)

From Stdlib Require Import List PeanoNat Lia Inclusion.
From Cordis Require Import Prelude Service Calculus Progress Termination Recovery Confluence
  Summary SubstSkip.
From Cordis Require Compose Dynamic SpawnConf.
Import ListNotations.

Section Paths.
  Context {K : Type} (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop).
  Context (Solo : K -> bool).

  (** Every output of the new side is related to one of the old. *)
  Definition OSurj : Prop := forall k o2, exists o1, O k o1 o2.

  Context (OS : OSurj) (o0 : Out Σ).

  Local Notation ProgS := (ProgS Σ R O Solo).

  Lemma spawnin_back D Pr H1 H2 (P1 P2 : @Prog K Σ C) : ProgS D Pr H1 H2 P1 P2 ->
    forall c, SpawnIn Σ c P2 -> SpawnIn Σ c P1.
  Proof.
    induction 1 as [H1 H2|H1 H2|H1 H2 k a1 a2 κ1 κ2 Hg Hop _ IH|H1 H2 k s1 s2 P1 P2 Hg Hs _ IH|H1 H2 c P1 P2 _ IH
                   |H1 H2 k a κ P2 Hk Hd Hsk _ IH|H1 H2 k a P1 κ Hk Hd Hsk _ IH
                   |H1 H2 k a κ a2 κ2 Hg Hsk _ IH|H1 H2 k a1 κ1 a κ Hg Hsk _ IH
                   |H1 H2 k s P1 P2 Hg Hin Hn Hs _ IH|H1 H2 k s P1 P2 Hg Hin Hn Hs _ IH];
      intros c' Hc.
    - inversion Hc.
    - inversion Hc.
    - inversion Hc as [|k' a' κ' o2 Hc'| |]; subst.
      destruct (OS k o2) as [o1 Ho]; apply (spi_op Σ c' k a1 κ1 o1); exact (IH o1 o2 Ho c' Hc').
    - inversion Hc as [| |k' s' P' Hc'|]; subst; apply spi_prov; exact (IH c' Hc').
    - inversion Hc as [P'| | |c'' P' Hc']; subst; [apply spi_here | apply spi_spawn; exact (IH c' Hc')].
    - apply (spi_op Σ c' k a κ o0); exact (IH o0 c' Hc).
    - inversion Hc as [|k' a' κ' o Hc'| |]; subst; exact (IH o c' Hc').
    - apply (spi_op Σ c' k a κ o0); exact (IH o0 c' Hc).
    - inversion Hc as [|k' a' κ' o Hc'| |]; subst; exact (IH o c' Hc').
    - apply spi_prov; exact (IH c' Hc).
    - inversion Hc as [| |k' s' P' Hc'|]; subst; exact (IH c' Hc').
  Qed.

  Lemma adp_forth D Pr H1 H2 (P1 P2 : @Prog K Σ C) : ProgS D Pr H1 H2 P1 P2 ->
    forall k, Solo k = false -> AllDoneProv Σ k P1 -> AllDoneProv Σ k P2.
  Proof.
    induction 1 as [H1 H2|H1 H2|H1 H2 k a1 a2 κ1 κ2 Hg Hop _ IH|H1 H2 k s1 s2 P1 P2 Hg Hs _ IH|H1 H2 c P1 P2 _ IH
                   |H1 H2 k a κ P2 Hk Hd Hsk _ IH|H1 H2 k a P1 κ Hk Hd Hsk _ IH
                   |H1 H2 k a κ a2 κ2 Hg Hsk _ IH|H1 H2 k a1 κ1 a κ Hg Hsk _ IH
                   |H1 H2 k s P1 P2 Hg Hin Hn Hs _ IH|H1 H2 k s P1 P2 Hg Hin Hn Hs _ IH];
      intros k0 Hk0 Ha.
    - inversion Ha.
    - apply adp_fail.
    - inversion Ha as [|k' a' κ' Hκ| | |]; subst; apply adp_op; intros o2.
      destruct (OS k o2) as [o1 Ho]; exact (IH o1 o2 Ho k0 Hk0 (Hκ o1)).
    - inversion Ha as [| |s' P'|k' s' P' Ha'|]; subst; [apply adp_here | apply adp_prov; exact (IH k0 Hk0 Ha')].
    - inversion Ha as [| | | |c' P' Ha']; subst; apply adp_spawn; exact (IH k0 Hk0 Ha').
    - inversion Ha as [|k' a' κ' Hκ| | |]; subst; exact (IH o0 k0 Hk0 (Hκ o0)).
    - apply adp_op; intros o; exact (IH o k0 Hk0 Ha).
    - inversion Ha as [|k' a' κ' Hκ| | |]; subst; exact (IH o0 k0 Hk0 (Hκ o0)).
    - apply adp_op; intros o; exact (IH o k0 Hk0 Ha).
    - inversion Ha as [| |s' P'|k' s' P' Ha'|]; subst; [congruence | exact (IH k0 Hk0 Ha')].
    - apply adp_prov; exact (IH k0 Hk0 Ha).
  Qed.
End Paths.

Section OneRow.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (Solo : K -> bool).
  Context (OS : OSurj Σ O) (o0 : Out Σ).
  Context (prog : C -> @Component K Σ C) (c0 : C) (c' : @Component K Σ C).
  Context (Hc : CompS Σ R O Solo (prog c0) c').

  Definition prog' : C -> @Component K Σ C := fun c => if C_eq_dec c c0 then c' else prog c.

  Lemma spawnin_new c : SpawnIn Σ c (body Σ c') -> SpawnIn Σ c (body Σ (prog c0)).
  Proof. destruct Hc as (_ & _ & _ & Hb & _); exact (spawnin_back Σ R O Solo OS o0 _ _ _ _ _ _ Hb c). Qed.

  Lemma above_back c c'' : Above Σ prog' c c'' -> Above Σ prog c c''.
  Proof.
    destruct Hc as (Hd & Hp & Hr & _ & _).
    unfold Above, Spawns, prog'.
    destruct (C_eq_dec c c0) as [->|_], (C_eq_dec c'' c0) as [->|_];
      intros [(k & H1 & H2)|[Hs|Hs]];
      try (left; exists k; split; [try rewrite Hp | try rewrite Hd]; assumption);
      right; try (right; try rewrite Hr; assumption); left; try apply spawnin_new; assumption.
  Qed.

  (** The obligations carry over by themselves: the new row checks
      nothing (bodies need not be bounded). *)
  Theorem obligations_subst rank Rb :
    RankInc Σ prog rank -> (forall c, rank c <= Rb) -> Obligations Σ prog' rank Rb.
  Proof.
    intros Hrank Hb; split; [|exact Hb].
    intros c c'' HA; exact (Hrank c c'' (above_back c c'' HA)).
  Qed.

  (** The rank carries over by itself: the new row checks nothing. *)
  Theorem rankinc_subst rank : RankInc Σ prog rank -> RankInc Σ prog' rank.
  Proof. intros Hrank c c'' HA; exact (Hrank c c'' (above_back c c'' HA)). Qed.

  (** So does the well-foundedness of [Above]. *)
  Theorem wf_subst :
    well_founded (fun c' c => Above Σ prog c c') -> well_founded (fun c' c => Above Σ prog' c c').
  Proof.
    intros Hwf; apply (wf_incl _ _ (fun c' c => Above Σ prog c c')); [|exact Hwf].
    intros c'' c HA; exact (above_back c c'' HA).
  Qed.

  (** The new row checks [AllDoneProv] for its solo keys. *)
  Theorem totalprov_subst :
    TotalProv Σ prog -> (forall k, In k (provs Σ c') -> Solo k = true -> AllDoneProv Σ k (body Σ c')) ->
    TotalProv Σ prog'.
  Proof.
    intros T Ts c k; unfold prog'; destruct (C_eq_dec c c0) as [->|_]; [|apply T].
    intros Hk; destruct (Solo k) eqn:Hg; [exact (Ts k Hk Hg)|].
    destruct Hc as (_ & Hp & _ & Hb & _).
    apply (adp_forth Σ R O Solo OS o0 _ _ _ _ _ _ Hb k Hg), T; rewrite Hp; exact Hk.
  Qed.

  (** The pairs the new row's operations form, with any row of the new
      catalog that may be installed beside it. *)
  Definition NewPairs (G : Op Σ -> Op Σ -> Prop) : Prop :=
    forall k a b c'', OpAt Σ k a (body Σ c') -> OpAt Σ k b (body Σ (prog' c'')) ->
      (forall k', In k' (provs Σ c') -> ~ In k' (provs Σ (prog' c''))) -> G a b /\ G b a.

  (** The pairs of two rows that stay. *)
  Definition OldPairs (G : Op Σ -> Op Σ -> Prop) : Prop :=
    forall k a b c c'', c <> c0 -> c'' <> c0 ->
      OpAt Σ k a (body Σ (prog c)) -> OpAt Σ k b (body Σ (prog c'')) ->
      (forall k', In k' (provs Σ (prog c)) -> ~ In k' (provs Σ (prog c''))) -> G a b.

  Lemma covers_old G : Covers Σ prog G -> OldPairs G.
  Proof. intros HG k a b c c'' _ _ Ha Hb Hd; apply (HG k a b); exists c, c''; auto. Qed.

  Theorem covers_subst G : OldPairs G -> NewPairs G -> Covers Σ prog' G.
  Proof.
    intros HG HN k a b (c & c'' & Ha & Hb & Hd).
    destruct (C_eq_dec c c0) as [E|Ne].
    - unfold prog' in Ha, Hd; rewrite E in Ha, Hd; destruct (C_eq_dec c0 c0) as [_|]; [|contradiction].
      exact (proj1 (HN k a b c'' Ha Hb Hd)).
    - destruct (C_eq_dec c'' c0) as [E''|Ne''].
      + assert (Hb' : OpAt Σ k b (body Σ c')).
        { unfold prog' in Hb; rewrite E'' in Hb; destruct (C_eq_dec c0 c0); [exact Hb | contradiction]. }
        apply (HN k b a c Hb' Ha).
        intros k' H1 H2; apply (Hd k' H2).
        unfold prog'; rewrite E''; destruct (C_eq_dec c0 c0); [exact H1 | contradiction].
      + unfold prog' in Ha, Hb, Hd; destruct (C_eq_dec c c0); [contradiction|].
        destruct (C_eq_dec c'' c0); [contradiction|]; exact (HG k a b c c'' Ne Ne'' Ha Hb Hd).
  Qed.

  (** ** The summary theorem for the new catalog *)

  (** Quiet is settled: [Above] of the old catalog well-founded is enough;
      the new row checks no bound. *)
  Corollary summary_settled_subst γ :
    well_founded (fun c' c => Above Σ prog c c') -> Reachable K_eq_dec Σ prog' γ ->
    quiet K_eq_dec Σ prog' γ -> settled Σ prog' γ.
  Proof. intros Hwf; apply summary_settled; exact (wf_subst Hwf). Qed.

  (** Termination needs no bound from the new row (nor from any row). *)
  Corollary summary_live_subst rank Rb γ :
    RankInc Σ prog rank -> (forall c, rank c <= Rb) ->
    Reachable K_eq_dec Σ prog' γ ->
    NoInfiniteRun K_eq_dec Σ prog' γ /\ (quiet K_eq_dec Σ prog' γ -> settled Σ prog' γ).
  Proof.
    intros Hrank Hbnd Hr.
    exact (summary_live K_eq_dec Σ prog' rank Rb γ (obligations_subst rank Rb Hrank Hbnd) Hr).
  Qed.

  Corollary summary_recovery_subst G n ls γ σ :
    Revertible Σ G -> OldPairs G -> NewPairs G ->
    shadow_run K_eq_dec Σ prog' n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers Σ γ n with Some f => is_installed Σ (life Σ f) = false | None => True end ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof. intros Hr HG HN; apply (summary_recovery K_eq_dec Σ prog' G); [exact (revertible_u Σ prog' G Hr) | exact (covers_subst G HG HN)]. Qed.

  Corollary summary_confluence_subst G rank ins γ1 γ2 rs1 rs2 :
    Compose.ConfHyps Σ G -> OldPairs G -> NewPairs G -> RankInc Σ prog rank ->
    Dynamic.DRun K_eq_dec Σ prog' (@init K Σ C) [] ins γ1 rs1 ->
    Dynamic.DRun K_eq_dec Σ prog' (@init K Σ C) [] ins γ2 rs2 ->
    quiet K_eq_dec Σ prog' γ1 -> quiet K_eq_dec Σ prog' γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    SpawnConf.AgreeL Σ (Dynamic.slab rs1 ins) (Dynamic.slab rs2 ins) γ1 γ2.
  Proof.
    intros Hch HG HN Hr.
    apply (summary_confluence K_eq_dec Σ prog' G rank); auto.
    - exact (Compose.confhyps_u Σ prog' G Hch).
    - exact (covers_subst G HG HN).
    - exact (rankinc_subst rank Hr).
  Qed.
End OneRow.
