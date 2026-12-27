(** * Nested effects read as the calculus' flat stack (edsl/FREER.md 33.9)

    The calculus keeps a flat undo stack: each instruction pushes one item
    ([Loading P acc w], newest first; [LUndo] pops the head), and acquiring
    a resource is one [UOp] on a world key ([Ext/RewindKeyFree.v]). The
    fork's core (from fork [52f2a7e], core 4.0.0-rc.16+fork; still so at
    +fork.10, [95c2dc2]) keeps, per
    fiber, a forest of effects instead: an effect registered on the fiber
    while the synchronous setup of another of its effects runs is a child
    of that effect, undone with it and kept or dropped with it by a rewind.
    The EDSL's fork line runs each effectful instruction as one effect of
    [@cordisjs/freer] and holds its resources inside it ([fiber.hold]).
    This file proves that the forest, read by its top-level nodes, behaves
    as the flat stack.

    Model. A run of one fiber is a sequence of events: [Open e] (the setup
    of effect [e] starts), [Close e] (it returned: [e] is registered with
    the effects collected meanwhile), [Abort] (it threw), [Bar] / [EndBar]
    (a dispatch calls a listener, or a setup of another fiber runs: what is
    registered meanwhile is not collected by the open setups of this
    fiber). [exec] is the core's bookkeeping: a stack of frames (the
    setups running, innermost first; [None] is a barrier), the top-level
    forest, and the list of teardowns run by rollbacks. A child is added
    at the end of its container; the undo of a node runs its own teardown,
    then its children, last first ([undo]): the core's [drain] pops the
    collected disposers, and a setup's own teardown is collected last.

    Statements.
    - [undo_rev]: the undo order of a forest is the reverse of its
      post-order ([flat]), the order in which the effects were closed.
      Grouping does not change last-in-first-out.
    - [exec_wb], [wb_flat], [wb_undo]: on a well-bracketed run without
      barriers ([WB s f]) [exec] builds [f]; [flat f] is the order of the
      closes of [s], so the undo order is exactly their reverse.
    - [exec_barrier]: a listener's run (or another fiber's setup) adds its
      own trees at top level and touches no open frame of this fiber.
    - [exec_abort]: a setup that throws leaves frames and forest as they
      were and runs the undo of what it collected: failure atomicity, as a
      failed operation pushes no item.
    - [wb_cut], [undo_cut], [log_cut]: keeping the first [n] top-level
      nodes is keeping a prefix of the run, cut at a bracket boundary; the
      dropped nodes are undone first, and the rewind log (the roots) is cut
      at the same place.
    - [acc_cut], [undo_blocks]: with [it] mapping a top-level node to its
      calculus item, the accumulator is [acc_of f = rev (map it f)]; the
      kept nodes give a suffix of it, the dropped ones the prefix that
      [LUndo] pops, and the undo of each top-level node is one block: the
      calculus' one [LUndo] is the implementation's undo of one tree.

    Not proved here: that each effectful instruction yields exactly one
    top-level node and that [it] is the calculus item of the instruction.
    That is the reading, as in [RewindKeyFree.v]: it rests on the random
    checks of edsl/test/layered-diff.mjs and edsl/test/fork.mjs. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.

Section Forest.
  Context {E : Type}.

  Inductive Tree : Type := Node (e : E) (kids : list Tree).

  Definition root (t : Tree) : E := match t with Node e _ => e end.

  (** A nested induction principle: the children of a node satisfy [P]. *)
  Fixpoint tree_ind' (P : Tree -> Prop) (H : forall e k, Forall P k -> P (Node e k)) (t : Tree) : P t :=
    match t with
    | Node e k =>
        H e k ((fix go (l : list Tree) : Forall P l :=
                  match l with
                  | [] => Forall_nil P
                  | x :: r => Forall_cons x (tree_ind' P H x) (go r)
                  end) k)
    end.

  (** Post-order: the order in which the effects of a tree were closed. *)
  Fixpoint flat (t : Tree) : list E :=
    match t with Node e k => concat (map flat k) ++ [e] end.

  (** Undo: the node's own teardown, then the children, last first. *)
  Fixpoint undo (t : Tree) : list E :=
    match t with Node e k => e :: concat (rev (map undo k)) end.

  Definition flat_forest (f : list Tree) : list E := concat (map flat f).
  Definition undo_forest (f : list Tree) : list E := concat (rev (map undo f)).

  Lemma rev_concat (L : list (list E)) : rev (concat L) = concat (rev (map (@rev E) L)).
  Proof.
    induction L as [|x L IH]; cbn; [reflexivity|].
    rewrite rev_app_distr, IH, concat_app; cbn. now rewrite app_nil_r.
  Qed.

  Lemma undo_rev_tree (t : Tree) : undo t = rev (flat t).
  Proof.
    induction t as [e k Hk] using tree_ind'; cbn.
    rewrite rev_app_distr; cbn. f_equal.
    rewrite rev_concat, map_map. f_equal. f_equal.
    induction Hk as [|x r Hx _ IH]; cbn; [reflexivity|]. now rewrite Hx, IH.
  Qed.

  Theorem undo_rev (f : list Tree) : undo_forest f = rev (flat_forest f).
  Proof.
    unfold undo_forest, flat_forest. rewrite rev_concat, map_map. f_equal. f_equal.
    apply map_ext. exact undo_rev_tree.
  Qed.
  (** ** The core's bookkeeping *)

  Inductive Ev : Type := Open (e : E) | Close (e : E) | Abort | Bar | EndBar.

  (** A frame is a running setup with the children collected so far, in
      registration order; [None] is a barrier. *)
  Definition Frame : Type := option (E * list Tree).

  Record St : Type := mkSt { frames : list Frame; top : list Tree; released : list E }.

  (** Register a closed effect: in the innermost frame of this fiber, or at
      top level under a barrier or outside any setup. *)
  Definition add (t : Tree) (σ : St) : St :=
    match frames σ with
    | Some (e, k) :: fs => mkSt (Some (e, k ++ [t]) :: fs) (top σ) (released σ)
    | _ => mkSt (frames σ) (top σ ++ [t]) (released σ)
    end.

  Context (E_eqb : E -> E -> bool) (E_eqb_refl : forall e, E_eqb e e = true).

  Definition step (σ : St) (v : Ev) : option St :=
    match v with
    | Open e => Some (mkSt (Some (e, []) :: frames σ) (top σ) (released σ))
    | Close e =>
        match frames σ with
        | Some (e', k) :: fs => if E_eqb e e' then Some (add (Node e k) (mkSt fs (top σ) (released σ))) else None
        | _ => None
        end
    | Abort =>
        match frames σ with
        | Some (_, k) :: fs => Some (mkSt fs (top σ) (released σ ++ undo_forest k))
        | _ => None
        end
    | Bar => Some (mkSt (None :: frames σ) (top σ) (released σ))
    | EndBar =>
        match frames σ with
        | None :: fs => Some (mkSt fs (top σ) (released σ))
        | _ => None
        end
    end.

  Fixpoint exec (s : list Ev) (σ : St) : option St :=
    match s with
    | [] => Some σ
    | v :: s' => match step σ v with Some σ' => exec s' σ' | None => None end
    end.

  Lemma exec_app (s1 s2 : list Ev) (σ : St) :
    exec (s1 ++ s2) σ = match exec s1 σ with Some σ' => exec s2 σ' | None => None end.
  Proof.
    revert σ; induction s1 as [|v s1 IH]; intros σ; cbn; [reflexivity|].
    destruct (step σ v); [apply IH | reflexivity].
  Qed.

  Definition add_all (f : list Tree) (σ : St) : St := fold_left (fun σ t => add t σ) f σ.

  Lemma add_all_app (f g : list Tree) (σ : St) : add_all (f ++ g) σ = add_all g (add_all f σ).
  Proof. unfold add_all. now rewrite fold_left_app. Qed.

  Lemma add_all_frame (f : list Tree) (e : E) (k : list Tree) fs tp r :
    add_all f (mkSt (Some (e, k) :: fs) tp r) = mkSt (Some (e, k ++ f) :: fs) tp r.
  Proof.
    revert k; induction f as [|t f IH]; intros k; cbn.
    - now rewrite app_nil_r.
    - unfold add_all in IH. rewrite IH. now rewrite <- app_assoc.
  Qed.

  Lemma add_all_barrier (f : list Tree) fs tp r :
    add_all f (mkSt (None :: fs) tp r) = mkSt (None :: fs) (tp ++ f) r.
  Proof.
    revert tp; induction f as [|t f IH]; intros tp; cbn.
    - now rewrite app_nil_r.
    - unfold add_all in IH. rewrite IH. now rewrite <- app_assoc.
  Qed.

  Lemma add_all_empty (f : list Tree) tp r :
    add_all f (mkSt [] tp r) = mkSt [] (tp ++ f) r.
  Proof.
    revert tp; induction f as [|t f IH]; intros tp; cbn.
    - now rewrite app_nil_r.
    - unfold add_all in IH. rewrite IH. now rewrite <- app_assoc.
  Qed.

  (** A well-bracketed run without barriers or failures, and the forest it
      builds, oldest first. *)
  Inductive WB : list Ev -> list Tree -> Prop :=
  | wb_nil : WB [] []
  | wb_node e s1 k s2 f : WB s1 k -> WB s2 f -> WB (Open e :: s1 ++ Close e :: s2) (Node e k :: f).

  Fixpoint closes (s : list Ev) : list E :=
    match s with
    | [] => []
    | Close e :: s' => e :: closes s'
    | _ :: s' => closes s'
    end.

  Lemma closes_app (s1 s2 : list Ev) : closes (s1 ++ s2) = closes s1 ++ closes s2.
  Proof. induction s1 as [|[] s1 IH]; cbn; try rewrite IH; reflexivity. Qed.

  Theorem exec_wb (s : list Ev) (f : list Tree) : WB s f -> forall σ, exec s σ = Some (add_all f σ).
  Proof.
    induction 1 as [|e s1 k s2 f H1 IH1 H2 IH2]; intros σ; [reflexivity|].
    destruct σ as [fs tp r]. cbn [exec step]. rewrite exec_app, IH1, add_all_frame; cbn.
    rewrite E_eqb_refl. rewrite IH2. reflexivity.
  Qed.

  Theorem wb_flat (s : list Ev) (f : list Tree) : WB s f -> flat_forest f = closes s.
  Proof.
    induction 1 as [|e s1 k s2 f H1 IH1 H2 IH2]; [reflexivity|].
    unfold flat_forest in *; cbn. rewrite closes_app; cbn. rewrite <- IH1, <- IH2, <- app_assoc. reflexivity.
  Qed.

  (** From the start, a run builds its forest at top level, and undoes it in
      the reverse order of the closes. *)
  Theorem wb_undo (s : list Ev) (f : list Tree) :
    WB s f -> exec s (mkSt [] [] []) = Some (mkSt [] f []) /\ undo_forest f = rev (closes s).
  Proof.
    intros H. split.
    - rewrite (exec_wb s f H). now rewrite add_all_empty.
    - rewrite undo_rev. now rewrite (wb_flat s f H).
  Qed.

  (** ** Listeners and other fibers *)

  (** A listener called by a dispatch inside a setup (or a setup of another
      fiber) registers its effects at top level: the open frames of this
      fiber, the effects they collected and the rollbacks are untouched. *)
  Theorem exec_barrier (t : list Ev) (ft : list Tree) (σ : St) :
    WB t ft -> exec (Bar :: t ++ [EndBar]) σ = Some (mkSt (frames σ) (top σ ++ ft) (released σ)).
  Proof.
    intros H. destruct σ as [fs tp r]. cbn [exec step frames top released].
    rewrite exec_app, (exec_wb t ft H), add_all_barrier. reflexivity.
  Qed.

  (** ** Failure atomicity *)

  (** A setup that throws registers nothing: frames and forest are as
      before, and what it collected is undone, last first. *)
  Theorem exec_abort (e : E) (t : list Ev) (k : list Tree) (σ : St) :
    WB t k -> exec (Open e :: t ++ [Abort]) σ = Some (mkSt (frames σ) (top σ) (released σ ++ undo_forest k)).
  Proof.
    intros H. destruct σ as [fs tp r]. cbn [exec step frames top released].
    rewrite exec_app, (exec_wb t k H), add_all_frame. reflexivity.
  Qed.

  Corollary abort_atomic (e : E) (t : list Ev) (k : list Tree) (σ σ' : St) :
    WB t k -> exec (Open e :: t ++ [Abort]) σ = Some σ' ->
    frames σ' = frames σ /\ top σ' = top σ /\ released σ' = released σ ++ rev (flat_forest k).
  Proof.
    intros H Hx. rewrite (exec_abort e t k σ H) in Hx. injection Hx as <-. cbn.
    rewrite undo_rev. auto.
  Qed.

  (** ** Cutting: rewind and local catch *)

  Theorem wb_cut (s : list Ev) (f : list Tree) (n : nat) :
    WB s f -> exists s1 s2, s = s1 ++ s2 /\ WB s1 (firstn n f) /\ WB s2 (skipn n f).
  Proof.
    intros H. revert n. induction H as [|e s1 k s2 f H1 _ H2 IH2]; intros n.
    - exists [], []. rewrite firstn_nil, skipn_nil. repeat split; constructor.
    - destruct n as [|n].
      + exists [], (Open e :: s1 ++ Close e :: s2). cbn. repeat split; [constructor | now constructor].
      + destruct (IH2 n) as (a & b & -> & Ha & Hb).
        exists (Open e :: s1 ++ Close e :: a), b. cbn. repeat split.
        * now rewrite <- app_assoc.
        * now constructor.
        * exact Hb.
  Qed.

  Lemma undo_forest_app (f g : list Tree) : undo_forest (f ++ g) = undo_forest g ++ undo_forest f.
  Proof. unfold undo_forest. now rewrite map_app, rev_app_distr, concat_app. Qed.

  (** The dropped top-level nodes are undone first, the kept ones stay. *)
  Theorem undo_cut (f : list Tree) (n : nat) :
    undo_forest f = undo_forest (skipn n f) ++ undo_forest (firstn n f).
  Proof. rewrite <- undo_forest_app. now rewrite firstn_skipn. Qed.

  (** The kept prefix is a state the run went through, with no setup open:
      the cut falls at a bracket boundary. *)
  Corollary exec_cut (s : list Ev) (f : list Tree) (n : nat) :
    WB s f -> exists s1 s2, s = s1 ++ s2 /\ closes s1 = flat_forest (firstn n f) /\
      exec s1 (mkSt [] [] []) = Some (mkSt [] (firstn n f) []) /\
      exec s (mkSt [] [] []) = exec s2 (mkSt [] (firstn n f) []).
  Proof.
    intros H. destruct (wb_cut s f n H) as (s1 & s2 & -> & H1 & H2).
    exists s1, s2. split; [reflexivity|]. split; [symmetry; exact (wb_flat s1 _ H1)|].
    assert (E1 : exec s1 (mkSt [] [] []) = Some (mkSt [] (firstn n f) [])) by (apply wb_undo; exact H1).
    split; [exact E1|]. rewrite exec_app, E1. reflexivity.
  Qed.

  (** The rewind log records the roots only: cutting the forest cuts it at
      the same place. *)
  Lemma log_cut (f : list Tree) (n : nat) : map root (firstn n f) = firstn n (map root f).
  Proof.
    revert n; induction f as [|t f IH]; intros [|n]; cbn; try reflexivity. now rewrite IH.
  Qed.

  (** ** The calculus' accumulator *)

  Context {A : Type} (it : Tree -> A).

  (** The accumulator read off a forest: one item per top-level node, newest
      first, as [Loading P acc w] holds it. *)
  Definition acc_of (f : list Tree) : list A := rev (map it f).

  Theorem acc_cut (f : list Tree) (n : nat) :
    acc_of f = acc_of (skipn n f) ++ acc_of (firstn n f).
  Proof.
    unfold acc_of. rewrite <- rev_app_distr, <- map_app. now rewrite firstn_skipn.
  Qed.

  (** The items [LUndo] pops first are the dropped nodes: as many as there
      are, and the kept nodes are the rest. *)
  Corollary acc_kept (f : list Tree) (n : nat) :
    firstn (length (skipn n f)) (acc_of f) = acc_of (skipn n f) /\
    skipn (length (skipn n f)) (acc_of f) = acc_of (firstn n f).
  Proof.
    rewrite (acc_cut f n). assert (L : length (acc_of (skipn n f)) = length (skipn n f))
      by (unfold acc_of; now rewrite length_rev, length_map).
    rewrite <- L. split.
    - now rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all.
    - now rewrite skipn_app, Nat.sub_diag, skipn_O, skipn_all.
  Qed.

  (** The undo of a forest is one block per top-level node, in the order of
      the accumulator: the calculus' one [LUndo] of an item is the
      implementation's undo of one tree. *)
  Theorem undo_blocks (f : list Tree) :
    undo_forest f = concat (map undo (rev f)) /\ map it (rev f) = acc_of f.
  Proof. unfold undo_forest, acc_of. now rewrite !map_rev. Qed.

End Forest.
