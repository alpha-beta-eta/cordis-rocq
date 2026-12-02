(** * The unloading guard in separation logic (research/session-types.md topic E, a first step)

    The calculus withdraws a provision only when no installed fiber still
    resolves it (the guard [held], [Ordering.unload_waits]); Jacobs and
    Balzer's higher-order locks read this as one owner reference that is
    reclaimed only once every client reference is dropped. Here the
    discipline is an implementation in HeapLang, Iris's concurrent language
    with a heap and explicit deallocation, and its safety is proved in Iris:

    - a provision is a state cell [st] and a reference count [rc]; [rc] is
      the number of clients, or -1 once withdrawn;
    - [resolve] takes a client reference while the provision is open, and
      fails once it is withdrawn (a withdrawn provision is not visible);
    - [use] reads the state through a client reference; [release] drops it;
    - [withdraw] waits until no client holds a reference, marks the
      provision withdrawn, and frees the state cell.

    The specifications ([resolve_spec], [use_spec], [release_spec],
    [withdraw_spec]) say that a client reference keeps the state allocated.
    [client_and_owner_safe] applies Iris's adequacy theorem to a program
    that runs a client and a withdrawing owner in parallel: no execution
    gets stuck, so no client ever reads a freed cell, whatever the
    interleaving.

    This is the guard alone, on one provision: no fibers, no undo logs, no
    dependency graph. It does not yet connect to the calculus (no
    refinement of [step]); research/verification.md T6 is that larger
    project. *)

From iris.algebra Require Import auth numbers.
From iris.base_logic.lib Require Import invariants.
From iris.heap_lang Require Import proofmode notation adequacy.
From iris.heap_lang.lib Require Import par.

(** ** The code *)
Definition new_prov : val :=
  λ: "v", (ref "v", ref #0).

Definition resolve : val :=
  rec: "resolve" "p" :=
    let: "rc" := Snd "p" in
    let: "n" := !"rc" in
    if: "n" < #0 then NONE
    else if: CAS "rc" "n" ("n" + #1) then SOME #() else "resolve" "p".

Definition use : val := λ: "p", !(Fst "p").

Definition release : val := λ: "p", FAA (Snd "p") #(-1) ;; #().

Definition withdraw : val :=
  rec: "withdraw" "p" :=
    if: CAS (Snd "p") #0 #(-1) then Free (Fst "p") else "withdraw" "p".

(** ** Ghost state: an authoritative count of client references *)
Class guardG Σ := GuardG { guard_authG :: inG Σ (authR natUR) }.
Definition guardΣ : gFunctors := #[GFunctor (authR natUR)].
Global Instance subG_guardΣ {Σ} : subG guardΣ Σ → guardG Σ.
Proof. solve_inG. Qed.

Section proofs.
  Context `{!heapGS Σ, !guardG Σ}.
  Let N := nroot .@ "guard".

  (** Open: [rc] counts the client references, and the state is allocated.
      Withdrawn: [rc] is -1, no client reference exists, the state is gone. *)
  Definition prov_inv (γ : gname) (st rc : loc) : iProp Σ :=
    ∃ n : Z, rc ↦ #n ∗
      ((⌜n = (-1)%Z⌝ ∗ own γ (● 0%nat)) ∨
       (∃ m : nat, ⌜n = Z.of_nat m⌝ ∗ own γ (● m) ∗ ∃ v, st ↦ v)).

  Definition is_prov (γ : gname) (p : val) : iProp Σ :=
    ∃ st rc : loc, ⌜p = (#st, #rc)%V⌝ ∗ inv N (prov_inv γ st rc).

  Definition client (γ : gname) : iProp Σ := own γ (◯ 1%nat).

  Global Instance is_prov_persistent γ p : Persistent (is_prov γ p).
  Proof. apply _. Qed.

  Lemma client_count γ m : own γ (● m) -∗ client γ -∗ ⌜1 ≤ m⌝%nat.
  Proof.
    iIntros "Ha Hf". iDestruct (own_valid_2 with "Ha Hf") as %[Hle _]%auth_both_valid_discrete.
    iPureIntro. by apply nat_included in Hle.
  Qed.

  Lemma new_prov_spec (v : val) :
    {{{ True }}} new_prov v {{{ γ p, RET p; is_prov γ p }}}.
  Proof.
    iIntros (Φ) "_ HΦ". rewrite /new_prov. wp_pures. wp_alloc rc as "Hrc". wp_alloc st as "Hst". wp_pures.
    iMod (own_alloc (● 0%nat)) as (γ) "Ha"; [by apply auth_auth_valid|].
    iMod (inv_alloc N _ (prov_inv γ st rc) with "[Hrc Hst Ha]") as "#I".
    { iNext. iExists 0%Z. iFrame "Hrc". iRight. iExists 0%nat. by iFrame. }
    iModIntro. iApply "HΦ". iExists st, rc. by iFrame "I".
  Qed.

  (** Resolving takes a client reference, or fails once withdrawn. *)
  Lemma resolve_spec γ p :
    {{{ is_prov γ p }}} resolve p {{{ r, RET r; ⌜r = NONEV⌝ ∨ ⌜r = SOMEV #()⌝ ∗ client γ }}}.
  Proof.
    iIntros (Φ) "#(%st & %rc & -> & I) HΦ". iLöb as "IH".
    wp_rec. wp_pures.
    wp_bind (! _)%E. iInv N as (n) "[Hrc Hb]". wp_load. iModIntro. iSplitL "Hrc Hb"; [iNext; iExists n; iFrame|].
    wp_pures. case_bool_decide as Hn; wp_pures.
    { iApply "HΦ". by iLeft. }
    wp_bind (CmpXchg _ _ _). iInv N as (n') "[Hrc Hb]".
    destruct (decide (n' = n)) as [->|Hne].
    - wp_cmpxchg_suc.
      iDestruct "Hb" as "[[%Hm _]|(%m & %Hm & Ha & Hst)]"; [lia|].
      iMod (own_update with "Ha") as "[Ha Hf]".
      { apply auth_update_alloc, (nat_local_update _ 0 (S m) 1). lia. }
      iModIntro. iSplitL "Hrc Ha Hst".
      { iNext. iExists (n + 1)%Z. iFrame "Hrc". iRight. iExists (S m). iFrame. iPureIntro. lia. }
      wp_pures. iApply "HΦ". iRight. by iFrame.
    - wp_cmpxchg_fail. iModIntro. iSplitL "Hrc Hb"; [iNext; iExists n'; iFrame|].
      wp_pures. by iApply "IH".
  Qed.

  (** A client reference keeps the state allocated: reading it is safe. *)
  Lemma use_spec γ p :
    {{{ is_prov γ p ∗ client γ }}} use p {{{ v, RET v; client γ }}}.
  Proof.
    iIntros (Φ) "[#(%st & %rc & -> & I) Hc] HΦ". wp_lam. wp_pures.
    iInv N as (n) "[Hrc Hb]".
    iDestruct "Hb" as "[[>-> >Ha]|(%m & >%Hm & >Ha & %v & Hst)]".
    { iDestruct (client_count with "Ha Hc") as %Hle. lia. }
    wp_load. iModIntro. iSplitL "Hrc Ha Hst".
    { iNext. iExists n. iFrame "Hrc". iRight. iExists m. by iFrame. }
    by iApply "HΦ".
  Qed.

  Lemma release_spec γ p :
    {{{ is_prov γ p ∗ client γ }}} release p {{{ RET #(); True }}}.
  Proof.
    iIntros (Φ) "[#(%st & %rc & -> & I) Hc] HΦ". wp_lam. wp_pures.
    wp_bind (FAA _ _). iInv N as (n) "[Hrc Hb]".
    iDestruct "Hb" as "[[>-> >Ha]|(%m & >%Hm & >Ha & Hst)]".
    { iDestruct (client_count with "Ha Hc") as %Hle. lia. }
    iDestruct (client_count with "Ha Hc") as %Hle.
    wp_faa.
    iMod (own_update_2 with "Ha Hc") as "Ha".
    { apply auth_update_dealloc, (nat_local_update _ _ (m - 1) 0). lia. }
    iModIntro. iSplitL "Hrc Ha Hst".
    { iNext. iExists (n + -1)%Z. iFrame "Hrc". iRight. iExists (m - 1)%nat. iFrame. iPureIntro. lia. }
    wp_pures. by iApply "HΦ".
  Qed.

  (** Withdrawing waits for the last client, then frees the state. *)
  Lemma withdraw_spec γ p :
    {{{ is_prov γ p }}} withdraw p {{{ RET #(); True }}}.
  Proof.
    iIntros (Φ) "#(%st & %rc & -> & I) HΦ". iLöb as "IH".
    wp_rec. wp_pures.
    wp_bind (CmpXchg _ _ _). iInv N as (n) "[Hrc Hb]".
    destruct (decide (n = 0%Z)) as [->|Hne].
    - wp_cmpxchg_suc.
      iDestruct "Hb" as "[[%Hm _]|(%m & %Hm & Ha & %v & Hst)]"; [lia|].
      assert (m = 0%nat) as -> by lia.
      iModIntro. iSplitL "Hrc Ha".
      { iNext. iExists (-1)%Z. iFrame "Hrc". iLeft. by iFrame. }
      wp_pures. wp_free. by iApply "HΦ".
    - wp_cmpxchg_fail. iModIntro. iSplitL "Hrc Hb"; [iNext; iExists n; iFrame|].
      wp_pures. by iApply "IH".
  Qed.

  (** A client that resolves, reads and releases, alongside an owner that
      withdraws: the client reads only while the state is allocated. *)
  Definition client_prog : val :=
    λ: "p", match: resolve "p" with NONE => #() | SOME <> => use "p" ;; release "p" end.

  Lemma client_prog_spec γ p : {{{ is_prov γ p }}} client_prog p {{{ RET #(); True }}}.
  Proof.
    iIntros (Φ) "#P HΦ". wp_lam. wp_apply (resolve_spec with "P"). iIntros (r) "[->|[-> Hc]]".
    - wp_pures. by iApply "HΦ".
    - wp_pures. wp_apply (use_spec with "[$P $Hc]"). iIntros (v) "Hc". wp_pures.
      wp_apply (release_spec with "[$P $Hc]"). iIntros "_". by iApply "HΦ".
  Qed.

  Definition scenario : expr :=
    let: "p" := new_prov #42 in (client_prog "p" ||| withdraw "p").

  Lemma scenario_spec `{!spawnG Σ} : {{{ True }}} scenario {{{ v, RET v; True }}}.
  Proof.
    iIntros (Φ) "_ HΦ". rewrite /scenario.
    wp_apply (new_prov_spec with "[//]"). iIntros (γ p) "#P". wp_pures.
    wp_apply (wp_par (λ _, True)%I (λ _, True)%I with "[] []").
    - wp_apply (client_prog_spec with "P"). done.
    - wp_apply (withdraw_spec with "P"). done.
    - iIntros (v1 v2) "_". iNext. by iApply "HΦ".
  Qed.
End proofs.

(** No interleaving of the client and the withdrawing owner gets stuck: in
    particular the client never reads a freed cell. *)
Definition clientΣ : gFunctors := #[heapΣ; guardΣ; spawnΣ].

Theorem client_and_owner_safe σ : adequate NotStuck scenario σ (λ _ _, True).
Proof.
  apply (heap_adequacy clientΣ). iIntros (?) "_".
  iApply (scenario_spec with "[//]"). by iIntros (v) "_".
Qed.
