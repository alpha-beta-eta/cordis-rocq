(** * A provided resource handle outlives every fiber that resolves it
    (edsl/PROTOTYPE.md 10.37)

    The EDSL lets a fiber acquire a resource and hand its handle to the
    fibers it spawns through a private key:

      (h <- resource "engine.cjs" ...)   ; an acquire: an undo item [UOp]
      (provide k (record [engine h]))    ; a provision: [UProv k p] above it
      (spawn child)                      ; the child declares k, reads h

    and the child's closures use [h] for as long as the child is installed.
    The runtime revokes a handle when its resource is released, so this is
    safe only if the provider releases nothing it acquired before the
    provision while some other fiber still resolves the provision. Here
    that is a theorem of the core calculus, read on the accumulator, where
    an acquire is any undo item (as in [Resource.v], whose [Live] it uses):

    - [acc_move]: a step changes a present fiber's accumulator in one of
      three ways: not at all, by pushing one item, or by popping its head,
      and a popped [UProv k p] is never relied on;
    - [below_kept]: while some other installed fiber resolves [p], the
      part of the owner's accumulator below [UProv k p] (everything
      acquired before the provision) is unchanged by any step;
    - [below_kept_run]: hence unchanged along every run each of whose
      states has such a fiber ([RunWhile]); [handle_live] reads it on
      resource items: an acquire below the provision stays [Live];
    - [dependent_relies]: an installed fiber whose view resolves [k] to
      [p] is such a fiber, and its provider holds [UProv k p]; so a child
      that declared the key keeps the handle valid for its whole
      installed life ([child_keeps_handle]).

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering.
From CordisErr Require Import Resource.
Import ListNotations.

Section HandleScope.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Label := (@Label C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation accf f := (acc_of Σ (life Σ f)).

  (** ** How one step changes one accumulator *)
  Definition Move (γ : State) (o : nat) (a a' : list (@Undo K Σ)) : Prop :=
    a' = a \/ (exists x, a' = x :: a) \/
    (exists x, a = x :: a' /\ forall k p, x = UProv Σ k p -> relied Σ γ o p = false).

  Lemma load_step_move (γ : State) n f P acc w :
    exists f', fibers Σ (load_step K_eq_dec Σ prog γ n f P acc w) n = Some f' /\
               (accf f' = acc \/ exists x, accf f' = x :: acc).
  Proof.
    unfold load_step; destruct P; cbn zeta;
      repeat match goal with |- context [match ?y with _ => _ end] => destruct y end;
      eexists; rewrite fibers_set_life, Nat.eqb_refl; (split; [reflexivity|]); cbn; eauto.
  Qed.

  Lemma held_head (γ : State) o k p acc :
    held Σ γ o (UProv Σ k p :: acc) = false -> relied Σ γ o p = false.
  Proof. cbn; destruct (relied Σ γ o p); [discriminate | reflexivity]. Qed.

  Local Ltac keep := solve [eexists; split; [first [eassumption | reflexivity] | left; reflexivity]].

  Theorem acc_move (γ γ' : State) ℓ o f :
    WF γ -> step γ ℓ = Some γ' -> fibers Σ γ o = Some f -> accf f <> [] ->
    exists f', fibers Σ γ' o = Some f' /\ Move γ o (accf f) (accf f').
  Proof.
    intros W H Ho Hne.
    pose proof (wf_names K_eq_dec Σ prog γ W o f Ho) as Hlt.
    assert (Same : forall f', fibers Σ γ' o = Some f' -> accf f' = accf f ->
              exists f', fibers Σ γ' o = Some f' /\ Move γ o (accf f) (accf f'))
      by (intros f' E1 E2; exists f'; split; [exact E1|left; exact E2]).
    assert (Rel : forall γ1 n0 f0 (l : Life Σ), fibers Σ γ1 o = fibers Σ γ o -> fibers Σ γ n0 = Some f0 ->
              (n0 = o -> acc_of Σ l = accf f0) ->
              exists f', fibers Σ (set_life Σ γ1 n0 f0 l) o = Some f' /\ Move γ o (accf f) (accf f')).
    { intros γ1 n0 f0 l E Hn0 Hl; rewrite fibers_set_life.
      destruct (Nat.eqb_spec o n0) as [->|]; [|rewrite E, Ho; keep].
      eexists; split; [reflexivity|]; cbn; rewrite Ho in Hn0; injection Hn0 as <-; left; exact (Hl eq_refl). }
    destruct ℓ as [c|n0|n0|n0|n0|n0|n0|n0|n0|n0|n0|n0 i|n0]; cbn [Calculus.step] in H.
    - (* OInsert *)
      destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (Same f); [|reflexivity]; cbn; unfold fupd; destruct (Nat.eqb_spec o (next Σ γ)); [lia | exact Ho].
    - (* ODispose *)
      destruct (fibers Σ γ n0) as [f0|] eqn:Hn0; [|discriminate]; injection H as <-.
      unfold set_fiber, with_fibers, fupd; cbn.
      destruct (Nat.eqb_spec o n0) as [->|]; [|keep].
      rewrite Ho in Hn0; injection Hn0 as <-; eexists; split; [reflexivity|]; left; reflexivity.
    - (* OReset *)
      destruct (fibers Σ γ n0) as [f0|] eqn:Hn0; [|discriminate].
      destruct (life Σ f0) as [[z|]| | |] eqn:Hl0; try discriminate; injection H as <-.
      apply (Rel γ n0 f0); auto; intros ->; rewrite Hl0; reflexivity.
    - (* LBegin *)
      destruct (fibers Σ γ n0) as [f0|] eqn:Hn0; [|discriminate].
      destruct (life Σ f0) as [[z|]| | |] eqn:Hl0; try discriminate.
      destruct (target Σ prog γ n0); [|discriminate]; injection H as <-.
      apply (Rel γ n0 f0); auto; intros ->; rewrite Ho in Hn0; injection Hn0 as <-.
      exfalso; apply Hne; rewrite Hl0; reflexivity.
    - (* LStep *)
      destruct (fibers Σ γ n0) as [f0|] eqn:Hn0; [|discriminate].
      destruct (life Σ f0) as [|P acc w| |] eqn:Hl0; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ n0 P w); [|discriminate]; injection H as <-.
      destruct (Nat.eq_dec o n0) as [<-|Hne0].
      + rewrite Ho in Hn0; injection Hn0 as <-.
        destruct (load_step_move γ o f P acc w) as (f' & E & [Ea|[x Ea]]);
          exists f'; split; auto; rewrite Hl0; cbn; [left; exact Ea | right; left; eauto].
      + rewrite (load_step_other_fiber K_eq_dec Σ prog γ n0 f0 P acc w o Hne0 ltac:(lia)); keep.
    - (* LDivert *)
      destruct (fibers Σ γ n0) as [f0|] eqn:Hn0; [|discriminate].
      destruct (life Σ f0) as [|P acc w| |] eqn:Hl0; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ n0 w); [discriminate|]; injection H as <-.
      apply (Rel γ n0 f0); auto; intros _; rewrite Hl0; reflexivity.
    - (* LLeave *)
      destruct (fibers Σ γ n0) as [f0|] eqn:Hn0; [|discriminate].
      destruct (life Σ f0) as [| |acc w|] eqn:Hl0; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ n0 w); [discriminate|]; injection H as <-.
      apply (Rel γ n0 f0); auto; intros _; rewrite Hl0; reflexivity.
    - (* LUndo: the only rule that pops *)
      destruct (fibers Σ γ n0) as [f0|] eqn:Hn0; [|discriminate].
      destruct (life Σ f0) as [| | |[|u acc] w z] eqn:Hl0; try discriminate.
      destruct (held Σ γ n0 (u :: acc)) eqn:Hh; [discriminate|].
      destruct (undo_step_shape K_eq_dec Σ γ γ' n0 f0 u acc w z H) as (γ1 & -> & E).
      destruct (Nat.eq_dec o n0) as [<-|Hne0].
      + rewrite Ho in Hn0; injection Hn0 as <-.
        rewrite fibers_set_life, Nat.eqb_refl; eexists; split; [reflexivity|]; cbn.
        right; right; exists u; rewrite Hl0; split; [reflexivity|].
        intros k p ->; exact (held_head γ o k p acc Hh).
      + rewrite fibers_set_life; destruct (Nat.eqb_spec o n0); [contradiction|]; rewrite E, Ho; keep.
    - (* LRetireChild: marks the child, pops nothing *)
      destruct (fibers Σ γ n0) as [f0|] eqn:Hn0; [|discriminate].
      destruct (life Σ f0) as [| | |[|[| |m'] acc] w z]; try discriminate.
      destruct (fibers Σ γ m') as [g|] eqn:Hg; [|discriminate].
      destruct (held Σ γ n0 (USpawn Σ m' :: acc) || disposed Σ g); [discriminate|]; injection H as <-.
      unfold set_fiber, with_fibers, fupd; cbn.
      destruct (Nat.eqb_spec o m') as [->|]; [|keep].
      rewrite Ho in Hg; injection Hg as <-; eexists; split; [reflexivity|]; left; reflexivity.
    - (* LUnloaded *)
      destruct (fibers Σ γ n0) as [f0|] eqn:Hn0; [|discriminate].
      destruct (life Σ f0) as [| | |[|u acc] w z] eqn:Hl0; try discriminate; injection H as <-.
      apply (Rel γ n0 f0); auto; intros ->; rewrite Ho in Hn0; injection Hn0 as <-.
      rewrite Hl0; reflexivity.
    - (* LRemove: only an Inactive fiber, whose accumulator is empty *)
      destruct (fibers Σ γ n0) as [f0|] eqn:Hn0; [|discriminate].
      destruct (life Σ f0) eqn:Hl0; try discriminate.
      destruct (disposed Σ f0 && negb (has_child Σ γ n0)); [|discriminate]; injection H as <-.
      cbn; unfold fupd; destruct (Nat.eqb_spec o n0) as [->|].
      + rewrite Ho in Hn0; injection Hn0 as <-; exfalso; apply Hne; rewrite Hl0; reflexivity.
      + keep.
    - (* OReact: pushes the child's [USpawn] *)
      destruct (fibers Σ γ n0) as [f0|] eqn:Hn0; [|discriminate].
      destruct (life Σ f0) as [| |acc w|] eqn:Hl0; try discriminate.
      destruct (nth_error (reacts Σ (prog (comp Σ f0))) i) as [c|]; [|discriminate].
      destruct (disposed Σ f0 || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      rewrite fibers_set_life; destruct (Nat.eqb_spec o n0) as [->|].
      + rewrite Ho in Hn0; injection Hn0 as <-; rewrite Hl0.
        eexists; split; [reflexivity|]; cbn; right; left; eauto.
      + cbn; unfold fupd; destruct (Nat.eqb_spec o (next Σ γ)); [lia|]; keep.
    - (* ORestart *)
      fold (step γ (ORestart n0)) in H.
      apply restart_shape in H as (f0 & acc & w & Hn0 & _ & [P Hl0] & ->).
      apply (Rel γ n0 f0); auto; intros _; destruct Hl0 as [Hl0|Hl0]; rewrite Hl0; reflexivity.
  Qed.

  (** ** The part below a relied-on provision does not move *)
  Definition Below (γ : State) (o : nat) (k : K) (p : nat) (post : list (@Undo K Σ)) : Prop :=
    exists f pre, fibers Σ γ o = Some f /\ accf f = pre ++ UProv Σ k p :: post.

  Theorem below_kept (γ γ' : State) ℓ o k p post :
    WF γ -> step γ ℓ = Some γ' -> relied Σ γ o p = true ->
    Below γ o k p post -> Below γ' o k p post.
  Proof.
    intros W H Hr (f & pre & Ho & Ea).
    assert (Hne : accf f <> []) by (rewrite Ea; destruct pre; discriminate).
    destruct (acc_move γ γ' ℓ o f W H Ho Hne) as (f' & Ho' & [E|[[x E]|(x & E & Hx)]]).
    - exists f', pre; split; [exact Ho'|]; rewrite E; exact Ea.
    - exists f', (x :: pre); split; [exact Ho'|]; rewrite E, Ea; reflexivity.
    - rewrite Ea in E; destruct pre as [|y pre]; cbn in E; injection E as <- E.
      + rewrite (Hx k p eq_refl) in Hr; discriminate.
      + exists f', pre; split; [exact Ho'|]; symmetry; exact E.
  Qed.

  (** Runs each of whose states satisfy [Q] (checked before every step). *)
  Fixpoint RunWhile (Q : State -> Prop) (γ : State) (ls : list Label) (γ' : State) : Prop :=
    match ls with
    | [] => γ' = γ
    | ℓ :: ls' => Q γ /\ exists γ1, step γ ℓ = Some γ1 /\ RunWhile Q γ1 ls' γ'
    end.

  Theorem below_kept_run (γ γ' : State) ls o k p post :
    WF γ -> RunWhile (fun s => relied Σ s o p = true) γ ls γ' ->
    Below γ o k p post -> Below γ' o k p post.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ W R B; cbn in R.
    - subst; exact B.
    - destruct R as (Hr & γ1 & H & R).
      exact (IH γ1 (preservation K_eq_dec Σ prog γ γ1 ℓ W H) R (below_kept γ γ1 ℓ o k p post W H Hr B)).
  Qed.

  (** On resource items: an acquire below the provision stays [Live]. *)
  Corollary handle_live (γ γ' : State) ls o k p post k' p' t g :
    WF γ -> RunWhile (fun s => relied Σ s o p = true) γ ls γ' ->
    Below γ o k p post -> In (UOp Σ k' p' t g) post -> Live Σ γ' t.
  Proof.
    intros W R B Hin.
    destruct (below_kept_run γ γ' ls o k p post W R B) as (f & pre & Ho & Ea).
    exists o, f, k', p', g; split; [exact Ho|]; rewrite Ea; apply in_or_app; right; right; exact Hin.
  Qed.

  (** ** A dependent is such a fiber *)
  Lemma dependent_relies (γ : State) m fm k p :
    WF γ -> fibers Σ γ m = Some fm -> is_installed Σ (life Σ fm) = true -> In (k, p) (view_of Σ (life Σ fm)) ->
    exists b fo, binds Σ γ k = Some b /\ pid Σ b = p /\ owner Σ b <> m /\
      fibers Σ γ (owner Σ b) = Some fo /\ In (UProv Σ k p) (accf fo) /\ relied Σ γ (owner Σ b) p = true.
  Proof.
    intros W Hm Hi Hin.
    destruct (wf_view K_eq_dec Σ prog γ W m fm k p Hm Hin) as (b & Hb & Hp & Ho).
    destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo & Hfo & _ & _ & Hu).
    exists b, fo; repeat split; auto; [rewrite <- Hp; exact Hu|].
    unfold relied; apply existsb_exists; exists m; split; [exact (in_names K_eq_dec Σ prog γ m fm W Hm)|].
    apply andb_true_intro; split; [apply negb_true_iff, Nat.eqb_neq; auto|].
    unfold resolves; rewrite Hm, Hi; cbn; apply existsb_exists; exists (k, p); split; [exact Hin|apply Nat.eqb_refl].
  Qed.

  (** A child that keeps resolving the key keeps every acquire below the
      provision held: for as long as [m] is installed with [(k, p)] in its
      view, the owner releases nothing it acquired before providing [k]. *)
  Definition Resolving (m : nat) (k : K) (p : nat) (s : State) : Prop :=
    exists fm, fibers Σ s m = Some fm /\ is_installed Σ (life Σ fm) = true /\ In (k, p) (view_of Σ (life Σ fm)).

  Theorem child_keeps_handle (γ γ' : State) ls m o k p post k' p' t g :
    WF γ -> RunWhile (Resolving m k p) γ ls γ' ->
    Below γ o k p post -> In (UOp Σ k' p' t g) post -> Live Σ γ' t.
  Proof.
    intros W R B Hin; apply (handle_live γ γ' ls o k p post k' p' t g W); [|exact B|exact Hin].
    revert γ W R B; induction ls as [|ℓ ls IH]; intros γ W R B; cbn in R |- *; [exact R|].
    destruct R as ((fm & Hm & Hi & Hv) & γ1 & H & R).
    assert (Hr : relied Σ γ o p = true).
    { destruct (dependent_relies γ m fm k p W Hm Hi Hv) as (b & fo & Hb & Hp & _ & Hfo & Hu & Hr).
      destruct B as (f & pre & Ho & Ea).
      destruct (wf_uprov K_eq_dec Σ prog γ W o f k p Ho ltac:(rewrite Ea; apply in_or_app; right; left; reflexivity))
        as (b' & Hb' & _ & Ho').
      rewrite Hb in Hb'; injection Hb' as <-; rewrite Ho' in Hr; exact Hr. }
    split; [exact Hr|]; exists γ1; split; [exact H|].
    exact (IH γ1 (preservation K_eq_dec Σ prog γ γ1 ℓ W H) R (below_kept γ γ1 ℓ o k p post W H Hr B)).
  Qed.
End HandleScope.
