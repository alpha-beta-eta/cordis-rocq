(** * The resume point of [ro_grow], decided by computation (edsl/FREER.md 26)

    [Ext/RewindOpt.v]'s [ro_grow] lets an unloading root resume as its
    component with the present optional keys, from a program given by a
    premise: a trace [Tr] of the new component, reading the new view, that
    produced the kept items ([Corr]). Unlike [Rewind.es_done]
    ([Ext/RewindResume.v]), the premise cannot be derived from the state:
    in [Ext/Optional.v] a component's body is chosen by the presence of
    its optional keys ([xbody]), so after the presence changes the new body
    need not begin with the kept items at all. What holds instead:

    - [cwalk] follows the body along the kept items, oldest first, and
      checks at each item what [Tr] and [Corr] ask (the instruction is an
      operation on the item's key with the logged operation, the key is a
      dependency resolving in the view to the item's pid); [cresume] is
      its program. [cwalk_sound], [cwalk_complete], [premise_iff]: when
      the kept items are all operations, the premise holds of [P] exactly
      when [cresume] returns [P]. So the premise is decided by a
      computation over the state; it needs a decidable equality on
      operations ([Op_eq_dec]), as [difftest/ExtractRewind.v]'s [rwalk].
    - [ro_grow_computed]: [ro_grow] with the computed point and without
      the trace premise; [ro_grow_resume]: every [ro_grow] step resumes at
      the computed point. In a [WF] state a rewinding root's items are all
      operations ([only_ops]).
    - [regrow]: a sufficient condition. If the kept items correspond to a
      trace of the old component and view, the new body is the old one,
      and every kept item's key is a dependency of the new component that
      the new view resolves to the item's pid, then they correspond to the
      same trace of the new component and view. [ro_grow_same_body] puts
      it together: then [cresume] succeeds and [ro_grow] can be taken.
      Which kept items meet the last condition is [ro_kept_pid]'s
      converse: it is necessary as well.

    Not covered. That the old trace exists in every state a run of
    [Ext/RewindOpt.v] reaches (the [RT] of [Ext/RewindResume.v] for these
    runs) is a premise of [ro_grow_same_body]: [Ext/RewindOpt.v] keeps
    [SInvW], not [EPInv]. When the body changes with the presence, the
    implementation's check is [cwalk]'s. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery StateInv Episode.
From Cordis Require Import Ext.Optional Ext.RewindOpt Ext.RewindResume.
Import ListNotations.

Section Check.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Variable Op_eq_dec : forall a b : Op Σ, {a = b} + {a <> b}.

  Local Notation State := (@State K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation View := (@View K).
  Local Notation Ev := (@Ev K Σ C).
  Local Notation oplog := (oplog Σ).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation kmem := (kmem K_eq_dec).
  Local Notation Tr := (Episode.Tr K_eq_dec Σ prog).
  Local Notation Corr := (Episode.Corr K_eq_dec Σ prog).
  Local Notation rho := (Episode.rho K_eq_dec Σ).
  Local Notation resolveI := (Episode.resolveI K_eq_dec Σ prog).
  Local Notation ownIt := (Episode.ownIt K_eq_dec Σ).
  Local Notation replayF := (replayF Σ).

  Definition OnlyOps (acc : list Undo) : Prop :=
    forall u, In u acc -> exists k p t g, u = UOp Σ k p t g.

  Lemma onlyops_tail u acc : OnlyOps (u :: acc) -> OnlyOps acc.
  Proof. intros H x Hx; exact (H x (or_intror Hx)). Qed.

  Definition pid_at (w : View) (k : K) (p : nat) : bool :=
    match lookup_view K_eq_dec k w with Some p' => Nat.eqb p' p | None => false end.

  (** Follow the body of [c] along [acc] (newest first), checking each
      item against [Tr] and [Corr]. *)
  Fixpoint cwalk (c : C) (γ : State) (w : View) (acc : list Undo) : option (list Ev * Prog) :=
    match acc with
    | [] => Some ([], cbody c)
    | UOp _ k p t _ :: acc' =>
        match cwalk c γ w acc' with
        | Some (evs, POp k' a' κ) =>
            if K_eq_dec k k' then
              match oplog γ t with
              | Some a =>
                  if Op_eq_dec a a' then
                    if kmem k (cdeps c) && pid_at w k p then
                      match resolveI c (rho γ w) evs k with
                      | Some s0 =>
                          match replayF (ownIt k evs) s0 with
                          | Some s1 =>
                              match run a 0 s1 with
                              | Some (_, _, o) => Some (TOp Σ k a :: evs, κ o)
                              | None => None
                              end
                          | None => None
                          end
                      | None => None
                      end
                    else None
                  else None
              | None => None
              end
            else None
        | _ => None
        end
    | _ => None
    end.

  Definition cresume (γ : State) (c : C) (w : View) (acc : list Undo) : option Prog :=
    match cwalk c γ w acc with Some (_, P) => Some P | None => None end.

  Lemma replayF_sound l s s' : replayF l s = Some s' -> Replay l s s'.
  Proof.
    revert s; induction l as [|[a t] l IH]; cbn; intros s H.
    - injection H as <-; constructor.
    - destruct (run a t s) as [[[s1 g] o]|] eqn:E; [|discriminate].
      eapply rp_cons; [exact E | exact (IH _ H)].
  Qed.

  Lemma cwalk_sound c γ w acc evs P :
    cwalk c γ w acc = Some (evs, P) -> Tr c (rho γ w) evs P /\ Corr γ c w acc evs.
  Proof.
    revert evs P; induction acc as [|u acc IH]; intros evs P H; cbn in H.
    - injection H as <- <-; split; constructor.
    - destruct u as [k p t g|k p|m]; try discriminate.
      destruct (cwalk c γ w acc) as [[evs0 P0]|] eqn:E; [|discriminate].
      destruct P0 as [| | k' a' κ | | ]; try discriminate.
      destruct (K_eq_dec k k') as [<-|]; [|discriminate].
      destruct (oplog γ t) as [a|] eqn:Ho; [|discriminate].
      destruct (Op_eq_dec a a') as [<-|]; [|discriminate].
      destruct (kmem k (cdeps c)) eqn:Hk; [|discriminate].
      destruct (pid_at w k p) eqn:Hp; [|discriminate]; cbn in H.
      destruct (resolveI c (rho γ w) evs0 k) as [s0|] eqn:R; [|discriminate].
      destruct (replayF (ownIt k evs0) s0) as [s1|] eqn:Rp; [|discriminate].
      destruct (run a 0 s1) as [[[s' g'] o]|] eqn:X; [|discriminate].
      injection H as <- <-.
      destruct (IH _ _ eq_refl) as [T Co].
      split.
      + eapply tr_op; [exact T | exact R | exact (replayF_sound _ _ _ Rp) | exact X].
      + apply co_op; [exact Co | exact Ho|]; rewrite Hk.
        unfold pid_at in Hp; destruct (lookup_view K_eq_dec k w) as [p'|]; [|discriminate].
        apply Nat.eqb_eq in Hp; subst p'; reflexivity.
  Qed.

  Lemma cwalk_complete c γ w acc evs P :
    OnlyOps acc -> Tr c (rho γ w) evs P -> Corr γ c w acc evs -> cwalk c γ w acc = Some (evs, P).
  Proof.
    intros OO T Co; revert P T OO.
    induction Co as [|k p t g a acc evs Co IH Ho Hk|k p s0 acc evs Co IH Hi|m c' acc evs Co IH Hf];
      intros P0 T OO.
    - inversion T; reflexivity.
    - inversion T as [|evs' k' a' κ s0 s1 s' g' o T' R Rp X| |]; subst.
      cbn; rewrite (IH _ T' (onlyops_tail _ _ OO)).
      destruct (K_eq_dec k k) as [_|]; [|contradiction].
      rewrite Ho; destruct (Op_eq_dec a a) as [_|]; [|contradiction].
      destruct (kmem k (cdeps c)) eqn:Ek.
      + unfold pid_at; rewrite Hk, Nat.eqb_refl; cbn.
        rewrite R, (replayF_spec Σ _ _ _ Rp), X; reflexivity.
      + exfalso; destruct (OO _ (or_intror Hk)) as (k1 & p1 & t1 & g1 & E); discriminate.
    - exfalso; destruct (OO _ (or_introl eq_refl)) as (k1 & p1 & t1 & g1 & E); discriminate.
    - exfalso; destruct (OO _ (or_introl eq_refl)) as (k1 & p1 & t1 & g1 & E); discriminate.
  Qed.

  Theorem premise_iff γ c w acc P :
    OnlyOps acc ->
    ((exists evs, Tr c (rho γ w) evs P /\ Corr γ c w acc evs) <-> cresume γ c w acc = Some P).
  Proof.
    intros OO; split.
    - intros (evs & T & Co); unfold cresume; rewrite (cwalk_complete c γ w acc evs P OO T Co); reflexivity.
    - unfold cresume; destruct (cwalk c γ w acc) as [[evs P']|] eqn:E; [|discriminate].
      intros [= <-]; exists evs; exact (cwalk_sound c γ w acc evs P' E).
  Qed.

  (** Same body, kept keys still resolved to the items' pids: the trace
      carries over. *)
  Lemma regrow γ c c' w w' acc evs P :
    Tr c (rho γ w) evs P -> Corr γ c w acc evs -> OnlyOps acc ->
    cbody c' = cbody c ->
    (forall k p t g, In (UOp Σ k p t g) acc -> kmem k (cdeps c') = true /\ lookup_view K_eq_dec k w' = Some p) ->
    Tr c' (rho γ w') evs P /\ Corr γ c' w' acc evs.
  Proof.
    intros T; revert acc; induction T as [|evs k a κ s0 s1 s' g o T IH R Rp X|evs k s0 P T IH|evs c0 P T IH];
      intros acc Co OO Eb Hn.
    - inversion Co; subst; rewrite <- Eb; split; constructor.
    - inversion Co as [|k' p t' g' a' acc' evs' Co' Ho Hk| |]; subst.
      assert (Hn' : forall k p t g, In (UOp Σ k p t g) acc' -> kmem k (cdeps c') = true /\ lookup_view K_eq_dec k w' = Some p)
        by (intros k0 p0 t0 g0 H0; exact (Hn k0 p0 t0 g0 (or_intror H0))).
      destruct (IH acc' Co' (onlyops_tail _ _ OO) Eb Hn') as [T' C'].
      destruct (Hn k p t' g' (or_introl eq_refl)) as [Hd' Hl'].
      assert (Hd : kmem k (cdeps c) = true).
      { destruct (kmem k (cdeps c)) eqn:E; [reflexivity|].
        destruct (OO _ (or_intror Hk)) as (k1 & p1 & t1 & g1 & E'); discriminate. }
      rewrite Hd in Hk.
      split.
      + eapply tr_op; [exact T' | | exact Rp | exact X].
        unfold Episode.resolveI in *; rewrite Hd' ; rewrite Hd in R.
        unfold Episode.rho in *; rewrite Hl'; rewrite Hk in R; exact R.
      + apply co_op; [exact C' | exact Ho|]; rewrite Hd'; exact Hl'.
    - inversion Co; subst; exfalso; destruct (OO _ (or_introl eq_refl)) as (k1 & p1 & t1 & g1 & E); discriminate.
    - inversion Co; subst; exfalso; destruct (OO _ (or_introl eq_refl)) as (k1 & p1 & t1 & g1 & E); discriminate.
  Qed.
End Check.

Section OptResume.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (xprog : C -> @XComponent K Σ C).
  Variable Op_eq_dec : forall a b : Op Σ, {a = b} + {a <> b}.

  Local Notation CC := (@Optional.C' K C).
  Local Notation State := (@State K Σ CC).
  Local Notation Fiber := (@Fiber K Σ CC).
  Local Notation Undo := (@Undo K Σ).
  Local Notation View := (@View K).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation prog' := (prog' K_eq_dec Σ xprog).
  Local Notation WF := (WF K_eq_dec Σ prog').
  Local Notation cdeps c := (deps Σ (prog' c)).
  Local Notation cprovs c := (provs Σ (prog' c)).
  Local Notation cbody c := (body Σ (prog' c)).
  Local Notation Tr := (Episode.Tr K_eq_dec Σ prog').
  Local Notation Corr := (Episode.Corr K_eq_dec Σ prog').
  Local Notation rho := (Episode.rho K_eq_dec Σ).
  Local Notation grown := (grown Σ xprog).
  Local Notation ROStep := (ROStep K_eq_dec Σ xprog).
  Local Notation cresume := (cresume K_eq_dec Σ prog' Op_eq_dec).
  Local Notation OnlyOps := (OnlyOps Σ).

  (** A root that provides nothing and holds no spawn item holds only
      operations. *)
  Lemma only_ops γ n f acc w z :
    WF γ -> fibers γ n = Some f -> cprovs (fcomp f) = [] -> life f = Unloading Σ acc w z ->
    RewindOpt.NoSp Σ acc -> OnlyOps acc.
  Proof.
    intros W Hn Hpv Hl NS [k p t g|k p|m] Hin.
    - eauto.
    - exfalso.
      assert (Hin' : In (UProv Σ k p) (acc_of (life f))) by (rewrite Hl; exact Hin).
      destruct (wf_uprov K_eq_dec Σ prog' γ W n f k p Hn Hin') as (b & Hb & _ & Ho).
      destruct (wf_bind K_eq_dec Σ prog' γ W k b Hb) as (fo & Hfo & _ & Hk & _).
      rewrite Ho, Hn in Hfo; injection Hfo as <-; unfold fprovs in Hk; rewrite Hpv in Hk; discriminate Hk.
    - exfalso; exact (NS m Hin).
  Qed.

  Theorem ro_grow_computed γ n f acc w w' P :
    WF γ -> fibers γ n = Some f -> life f = Unloading Σ acc w None -> disposed f = false ->
    parent f = None -> cprovs (fcomp f) = [] -> RewindOpt.NoSp Σ acc ->
    resolve Σ γ (cdeps (grown γ f)) = Some w' ->
    cresume γ (grown γ f) w' acc = Some P ->
    ROStep γ (set_fiber Σ γ n (mkFiber Σ (grown γ f) None false (Loading Σ P acc w'))).
  Proof.
    intros W Hn Hl Hd Hpar Hpv NS Hr Hc.
    destruct (proj2 (premise_iff K_eq_dec Σ prog' Op_eq_dec γ (grown γ f) w' acc P
                       (only_ops γ n f acc w None W Hn Hpv Hl NS)) Hc) as (evs & T & Co).
    exact (ro_grow K_eq_dec Σ xprog γ n f acc w w' P evs Hn Hl Hd Hpar Hpv NS Hr T Co).
  Qed.

  Theorem ro_grow_resume γ n f acc w w' P evs :
    WF γ -> fibers γ n = Some f -> life f = Unloading Σ acc w None ->
    cprovs (fcomp f) = [] -> RewindOpt.NoSp Σ acc ->
    Tr (grown γ f) (rho γ w') evs P -> Corr γ (grown γ f) w' acc evs ->
    cresume γ (grown γ f) w' acc = Some P.
  Proof.
    intros W Hn Hl Hpv NS T Co.
    exact (proj1 (premise_iff K_eq_dec Σ prog' Op_eq_dec γ (grown γ f) w' acc P
                    (only_ops γ n f acc w None W Hn Hpv Hl NS)) (ex_intro _ evs (conj T Co))).
  Qed.

  (** When the presence does not change the body and the kept keys keep
      their providers, the old trace is the new one. *)
  Theorem ro_grow_same_body γ n f acc w w' evs P :
    WF γ -> fibers γ n = Some f -> life f = Unloading Σ acc w None -> disposed f = false ->
    parent f = None -> cprovs (fcomp f) = [] -> RewindOpt.NoSp Σ acc ->
    resolve Σ γ (cdeps (grown γ f)) = Some w' ->
    Tr (fcomp f) (rho γ w) evs P -> Corr γ (fcomp f) w acc evs ->
    cbody (grown γ f) = cbody (fcomp f) ->
    (forall k p t g, In (UOp Σ k p t g) acc ->
       kmem K_eq_dec k (cdeps (grown γ f)) = true /\ lookup_view K_eq_dec k w' = Some p) ->
    cresume γ (grown γ f) w' acc = Some P /\
    ROStep γ (set_fiber Σ γ n (mkFiber Σ (grown γ f) None false (Loading Σ P acc w'))).
  Proof.
    intros W Hn Hl Hd Hpar Hpv NS Hr T Co Eb Hk.
    pose proof (only_ops γ n f acc w None W Hn Hpv Hl NS) as OO.
    destruct (regrow K_eq_dec Σ prog' γ (fcomp f) (grown γ f) w w' acc evs P T Co OO Eb Hk) as [T' C'].
    split; [exact (ro_grow_resume γ n f acc w w' P evs W Hn Hl Hpv NS T' C')|].
    exact (ro_grow K_eq_dec Σ xprog γ n f acc w w' P evs Hn Hl Hd Hpar Hpv NS Hr T' C').
  Qed.
End OptResume.
