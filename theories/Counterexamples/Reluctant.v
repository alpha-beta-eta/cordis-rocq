(** * Reluctant optional references break confluence (research topic 5, second half)

    docs/research/components-dsu.md C1, step 3. OSGi Declarative Services binds
    an optional reference [0..1] under one of two policy options. The
    default, reluctant, does not reactivate a component when a service for
    an unbound optional reference appears later; greedy does. Extension 1
    (Ext/Optional.v) is greedy: a fiber reloads whenever the set of present
    optional keys changes, in either direction, and its final state does
    not depend on the schedule ([Ext/OptConfluence.v]).

    [rstep] is the reluctant variant: a fiber reloads only when an optional
    key it chose has gone, not when one has appeared. On the system of
    [Ext/Examples.v] (B optionally uses A's [llm]) the two schedules there
    both end quiet under [rstep] with no failure, from the same inputs,
    and disagree: B keeps the variant without [llm] when it started first
    ([reluctant_not_confluent]). So to make the outcome independent of
    activation order, an optional reference must be greedy. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Services.Registry.
From Cordis Require Import Ext.Optional Ext.Examples.
Import ListNotations.

Section Reluctant.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (xprog : C -> @XComponent K Σ C).

  Local Notation CC := (@Optional.C' K C).
  Local Notation State := (@State K Σ CC).
  Local Notation Fiber := (@Fiber K Σ CC).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation prog' := (prog' K_eq_dec Σ xprog).
  Local Notation step := (step K_eq_dec Σ prog').
  Local Notation present := (present Σ xprog).
  Local Notation recomp := (recomp Σ xprog).

  (** Every optional key chosen when [f] began is still present. *)
  Definition rfresh (γ : State) (f : Fiber) : bool :=
    forallb (fun k => kmem K_eq_dec k (present γ (fst (fcomp f)))) (snd (fcomp f)).

  (** [xstep] with [rfresh] in place of [fresh]. *)
  Definition rstep (γ : State) (ℓ : @Calculus.Label C) : option State :=
    match ℓ with
    | LBegin n =>
        match fibers γ n with
        | Some f =>
            match life f with
            | Inactive _ None => step (recomp γ n f) (LBegin n)
            | _ => None
            end
        | None => None
        end
    | LStep n =>
        match fibers γ n with
        | Some f => if rfresh γ f then step γ (LStep n) else None
        | None => None
        end
    | LDivert n =>
        match fibers γ n with
        | Some f =>
            if rfresh γ f then step γ (LDivert n)
            else match life f with
                 | Loading _ _ acc w => Some (set_life Σ γ n f (Unloading Σ acc w None))
                 | _ => None
                 end
        | None => None
        end
    | LLeave n =>
        match fibers γ n with
        | Some f =>
            if rfresh γ f then step γ (LLeave n)
            else match life f with
                 | Active _ acc w => Some (set_life Σ γ n f (Unloading Σ acc w None))
                 | _ => None
                 end
        | None => None
        end
    | _ => step γ (xlab ℓ)
    end.

  Fixpoint rrun (γ : State) (ls : list (@Calculus.Label C)) : option State :=
    match ls with
    | [] => Some γ
    | ℓ :: ls' => match rstep γ ℓ with Some γ' => rrun γ' ls' | None => None end
    end.

  Definition rquiet (γ : State) : Prop :=
    forall n ℓ, In ℓ (@lifecycle_labels C n) -> rstep γ ℓ = None.

  Definition NoFailedX (γ : State) : Prop :=
    forall n f e, fibers γ n = Some f -> life f <> Inactive Σ (Some e).
End Reluctant.

(** ** The counterexample, on the system of [Ext/Examples.v] *)
Module RelEx.
  Import OptEx.

  Definition rrunO := rrun Nat.eq_dec ΣR xprogO.
  Definition rstepO := rstep Nat.eq_dec ΣR xprogO.

  (** The inputs of both schedules: insert A, then B. *)
  Definition ins : list (@Calculus.Label bool) := [OInsert true; OInsert false].

  (** A first: B begins with [llm] present (the labels of [a_first]). *)
  Definition ra := rrunO S0 (ins ++ [LBegin 0; LStep 0; LStep 0;
                                     LBegin 1; LStep 1; LStep 1; LStep 1; LStep 1]).
  (** B first: it loads the variant without [llm] (the labels of
      [b_first_early]), and reluctance keeps it there. *)
  Definition rb := rrunO S0 (ins ++ [LBegin 1; LStep 1; LStep 1; LStep 1;
                                     LBegin 0; LStep 0; LStep 0]).

  Definition γa := Eval vm_compute in match ra with Some γ => γ | None => S0 end.
  Definition γb := Eval vm_compute in match rb with Some γ => γ | None => S0 end.

  Lemma ra_eq : ra = Some γa. Proof. vm_compute; reflexivity. Qed.
  Lemma rb_eq : rb = Some γb. Proof. vm_compute; reflexivity. Qed.

  (** Both end with A and B Active; tool 7 is 1 with [llm], 0 without. *)
  Example ra_obs : obs (Some γa) = Some (Some 2, Some 2, Some (Some 1), Some (Some 5), Some [llm]).
  Proof. reflexivity. Qed.
  Example rb_obs : obs (Some γb) = Some (Some 2, Some 2, Some (Some 0), Some None, Some []).
  Proof. reflexivity. Qed.

  Ltac quiet_by_computation :=
    intros n ℓ Hin; destruct n as [|[|n]];
    [ cbn in Hin; repeat (destruct Hin as [<-|Hin]; [vm_compute; reflexivity|]); destruct Hin
    | cbn in Hin; repeat (destruct Hin as [<-|Hin]; [vm_compute; reflexivity|]); destruct Hin
    | cbn in Hin; repeat (destruct Hin as [<-|Hin]; [reflexivity|]); destruct Hin ].

  Lemma γa_quiet : rquiet Nat.eq_dec ΣR xprogO γa.
  Proof. quiet_by_computation. Qed.
  Lemma γb_quiet : rquiet Nat.eq_dec ΣR xprogO γb.
  Proof. quiet_by_computation. Qed.

  Lemma no_failed (γ : @State nat ΣR (@Optional.C' nat bool)) :
    (forall n, n >= 2 -> fibers ΣR γ n = None) ->
    (forall n f, n < 2 -> fibers ΣR γ n = Some f -> tag γ n = Some 2) ->
    NoFailedX ΣR γ.
  Proof.
    intros Hout Hin; unfold NoFailedX; intros n f e Hn Hl.
    destruct (Nat.lt_ge_cases n 2) as [Hlt|Hge]; [|pose proof (Hout n Hge); congruence].
    pose proof (Hin n f Hlt Hn) as Ht; unfold tag in Ht.
    destruct (fibers ΣR γ n) as [f'|]; [|discriminate].
    injection Hn as ->; rewrite Hl in Ht; discriminate.
  Qed.

  Lemma γa_ok : NoFailedX ΣR γa.
  Proof.
    refine (no_failed γa _ _).
    - intros [|[|n]] H; [lia | lia | cbn; reflexivity].
    - intros [|[|n]] f H Hn; [reflexivity | reflexivity | lia].
  Qed.
  Lemma γb_ok : NoFailedX ΣR γb.
  Proof.
    refine (no_failed γb _ _).
    - intros [|[|n]] H; [lia | lia | cbn; reflexivity].
    - intros [|[|n]] f H Hn; [reflexivity | reflexivity | lia].
  Qed.

  (** Same inputs, both quiet, no failure, different outcomes: B's chosen
      presence and the tool it registered depend on the schedule. *)
  Theorem reluctant_not_confluent :
    exists γ1 γ2, ra = Some γ1 /\ rb = Some γ2 /\
      rquiet Nat.eq_dec ΣR xprogO γ1 /\ rquiet Nat.eq_dec ΣR xprogO γ2 /\
      NoFailedX ΣR γ1 /\ NoFailedX ΣR γ2 /\
      reg_at γ1 tools 7 = Some (Some 1) /\ reg_at γ2 tools 7 = Some (Some 0) /\
      option_map (fun f => snd (Calculus.comp ΣR f)) (fibers ΣR γ1 1) = Some [llm] /\
      option_map (fun f => snd (Calculus.comp ΣR f)) (fibers ΣR γ2 1) = Some [].
  Proof.
    exists γa, γb; split; [exact ra_eq|]; split; [exact rb_eq|].
    split; [exact γa_quiet|]; split; [exact γb_quiet|].
    split; [exact γa_ok|]; split; [exact γb_ok|].
    repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity.
  Qed.

  (** Under the greedy rule the second schedule is not quiet: B must
      reload ([Ext/Examples.v], [b_must_reload]); here it need not. *)
  Example greedy_reloads_reluctant_does_not :
    (match xstepO γb (LLeave 1) with Some _ => true | None => false end,
     match rstepO γb (LLeave 1) with Some _ => true | None => false end) = (true, false).
  Proof. vm_compute; reflexivity. Qed.
End RelEx.
