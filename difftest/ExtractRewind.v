(** * Local rewind as a reference for edsl/runtime/rt.js

    An executable form of [theories/Ext/Rewind.v]'s extended step [EStep],
    under the core rules (no [ViewFail]: the test programs do not fail,
    and no theorem covers rewinding under [ViewFail]). The service is
    rt.js's: [Services/Listeners.v]'s contributions (natural numbers, as in
    [ExtractRt.v]) plus a read, [RRead], that leaves the state as it is and
    whose inverse is the identity. A read is an operation like any other,
    so it is an item on the undo stack ([UOp]) and [Kept] counts it: a
    program that put something after reading a replaced key has to be
    undone back past the read. rt.js puts the reads of freer plugins on the
    stack for this reason (edsl/FREER.md 21.4). Outputs are [unit]: rt.js
    hands the read value to the program, which the calculus does not
    model; the test programs ignore it.

    The table. A component is a pair [(i, ks)]: the base component [i] of
    the case with the keys [ks] dropped from its dependencies. So
    [drop (i, ks) ks' = (i, ks ++ ks')], and [Hdeps], [Hprovs], [Hbody]
    hold by definition ([kdrop (ks ++ ks')] and [kdrop ks' ∘ kdrop ks]
    filter the same keys).

    The resume point. [es_done] and [es_deeper] take the program to resume
    from a premise: some trace [Tr] of the dropped component, reading the
    current view, that produced the kept items ([Corr]). Here [rwalk]
    computes it: it follows the body along the kept items, oldest first,
    and checks for each item what [Tr] and [Corr] ask of it (the next
    instruction is an operation on the item's key, the key is a dependency
    of the dropped component and resolves in the view to the item's pid,
    the ghost log has the item's operation, the provision has an initial
    state). The service's outputs are [unit], so the continuation is
    applied to [tt]. That a computed program is one the premise allows is
    proved in [theories/Ext/RewindResume.v] for [walk], the same walk
    without the checks and for any output type ([ri_done_computed],
    [ri_deeper_computed]): in a state reached without reactions the checks
    [rwalk] makes always pass.

    The rewind. [RRewind n ks] is [es_rewind]: a running root fiber; it
    may provide keys if its program provides each of them on every path
    to [Done] ([TotF], checked by [rtotf]; from Rewind.v's revision of
    2026-12-27, e5dd5ee), and may hold spawn items (from the revision
    after it, [es_retire]). [rkept] keeps operations only, so a providing
    fiber undoes its provide items by the core [LUndo], under the guard
    [held], and a spawning one first disposes each child by the core
    [LRetireChild]; the child unloads and is removed, then [LUndo] takes
    the spawn item. The kept items are operations, so [rwalk] meets
    neither.

    The phases are [Rewind.v]'s, with the component of [PWait] and
    [PGive] in this table. [RL ℓ] is a core label, dispatched by the phase
    of the fiber it names: in [PRun] any lifecycle label ([es_run]); in
    [PRew] [LUndo] ([es_undo]), [LRetireChild] ([es_retire]) and
    [LUnloaded] ([es_rew_unloaded]); in [PGive] [LUndo] and [LUnloaded]
    ([es_unloaded]); orchestration labels as
    [orch_ok] allows. Every other rule has a label of its own.

    Compile from the repository root with [-Q theories Cordis]. *)

From Stdlib Require Import List PeanoNat Bool Permutation.
From Cordis Require Import Prelude Service Calculus Services.Listeners Episode.
Import ListNotations.

Inductive ROp : Type := ROn (v : nat) | RRead.

Definition rrun (a : ROp) (t : nat) (s : list nat) : option (list nat * (list nat -> list nat) * unit) :=
  match a with
  | ROn v => Some (s ++ [v], remove_first nat Nat.eq_dec v, tt)
  | RRead => Some (s, fun x => x, tt)
  end.

Definition ΣL : Service := {|
  St := list nat; st_eq := @Permutation nat; st_eq_equiv := Permutation_Equivalence nat;
  Op := ROp; Out := unit; run := rrun
|}.
Definition RC : Type := (nat * list nat)%type.
Definition RProg := @Prog nat ΣL RC.
Definition RComp := @Component nat ΣL RC.
Definition RState := @State nat ΣL RC.
Definition RUndo := @Undo nat ΣL.
Definition RLife := @Life nat ΣL RC.
Definition RFiber := @Fiber nat ΣL RC.
Definition RView := list (nat * nat).

Definition rkdrop (ks l : list nat) : list nat := filter (fun k => negb (kmem Nat.eq_dec k ks)) l.
Definition rwdrop (ks : list nat) (w : RView) : RView := filter (fun kp => negb (kmem Nat.eq_dec (fst kp) ks)) w.

(** The table of a case: the base components, with dropped keys taken out. *)
Definition rprog (base : nat -> RComp) (c : RC) : RComp :=
  let b := base (fst c) in mkComponent (rkdrop (snd c) (deps ΣL b)) (provs ΣL b) (body ΣL b) (reacts ΣL b).

Definition rstep (base : nat -> RComp) (γ : RState) (ℓ : @Label RC) : option RState :=
  step Nat.eq_dec ΣL (rprog base) γ ℓ.

(** Builders for the bodies of the base components. *)
Definition rput (k v : nat) (P : RProg) : RProg := POp (Σ := ΣL) k (ROn v) (fun _ => P).
Definition rread (k : nat) (P : RProg) : RProg := POp (Σ := ΣL) k RRead (fun _ => P).
Definition rprovide (k : nat) (P : RProg) : RProg := PProvide (Σ := ΣL) k (@nil nat) P.
Definition rspawn (c : nat) (P : RProg) : RProg := PSpawn (Σ := ΣL) (c, []) P.
Definition rdone : RProg := PDone (Σ := ΣL).
Definition rfail : RProg := PFail (Σ := ΣL).
Definition rcomp (deps provs : list nat) (body : RProg) : RComp := mkComponent deps provs body [].

Definition lop_eqb (a b : ROp) : bool :=
  match a, b with
  | ROn x, ROn y => Nat.eqb x y
  | RRead, RRead => true
  | _, _ => false
  end.

Definition onat_eqb (a b : option nat) : bool :=
  match a, b with Some x, Some y => Nat.eqb x y | None, None => true | _, _ => false end.

Fixpoint view_eqb (a b : RView) : bool :=
  match a, b with
  | [], [] => true
  | (k, p) :: a', (k', p') :: b' => Nat.eqb k k' && Nat.eqb p p' && view_eqb a' b'
  | _, _ => false
  end.

Fixpoint list_eqb (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Nat.eqb x y && list_eqb a' b'
  | _, _ => false
  end.

(** Follow [P] along [items], oldest first; see the file header. *)
Fixpoint rwalk (γ : RState) (ds : list nat) (w : RView) (P : RProg) (items : list RUndo) : option RProg :=
  match items with
  | [] => Some P
  | UOp _ k p t _ :: rest =>
      match P with
      | POp k' a κ =>
          let logged := match oplog ΣL γ t with Some a' => lop_eqb a' a | None => false end in
          let init := match inilog ΣL γ p with Some _ => true | None => false end in
          if Nat.eqb k k' && kmem Nat.eq_dec k ds && onat_eqb (lookup_view Nat.eq_dec k w) (Some p) && logged && init
          then rwalk γ ds w (κ tt) rest
          else None
      | _ => None
      end
  | _ => None
  end.

(** [AllDoneProv k P] for a service with output [unit]: every path of [P] to [PDone] provides [k]. *)
Fixpoint radp (k : nat) (P : RProg) : bool :=
  match P with
  | PDone => false
  | PFail => true
  | POp _ _ κ => radp k (κ tt)
  | PProvide k' _ P' => Nat.eqb k k' || radp k P'
  | PSpawn _ P' => radp k P'
  end.

(** [TotF]: the program provides each key of the component on every path to [PDone]. *)
Definition rtotf (c : RComp) : bool := forallb (fun k => radp k (body ΣL c)) (provs ΣL c).

Definition rkept (ks : list nat) (acc : list RUndo) : bool :=
  forallb (fun u => match u with UOp _ k _ _ _ => negb (kmem Nat.eq_dec k ks) | _ => false end) acc.


Inductive RPhase : Type :=
| RRun
| RRew (ks : list nat)
| RWait (c : RC) (ks : list nat)
| RGive (c : RC).

Definition RPh : Type := nat -> RPhase.
Definition rph0 : RPh := fun _ => RRun.
Definition rset (ph : RPh) (n : nat) (x : RPhase) : RPh := fun m => if Nat.eqb m n then x else ph m.

Inductive RLabel : Type :=
| RL (ℓ : @Label RC)
| RRewind (n : nat) (ks : list nat)
| RDone (n : nat)
| RResume (n : nat)
| RGiveUp (n : nat) (restart : bool)
| RDeeper (n : nat) (ks' : list nat).

Definition is_run (x : RPhase) : bool := match x with RRun => true | _ => false end.

Definition set_comp (γ : RState) (n : nat) (f : RFiber) (c : RC) (l : RLife) : RState :=
  set_fiber ΣL γ n (mkFiber ΣL c (parent ΣL f) (disposed ΣL f) l).

Definition restep (base : nat -> RComp) (γ : RState) (ph : RPh) (ℓ : RLabel) : option (RState * RPh) :=
  let st := rstep base γ in
  match ℓ with
  | RL l =>
      let core_n n := match ph n with
        | RRun => option_map (fun g => (g, ph)) (st l)
        | RRew _ => match l with
                    | LUndo _ | LRetireChild _ => option_map (fun g => (g, ph)) (st l)
                    | LUnloaded _ => option_map (fun g => (g, rset ph n RRun)) (st l)
                    | _ => None end
        | RGive c => match l with
                     | LUndo _ => option_map (fun g => (g, ph)) (st l)
                     | LUnloaded _ =>
                         match st l with
                         | Some g1 => match fibers ΣL g1 n with
                                      | Some f1 => Some (set_comp g1 n f1 c (life ΣL f1), rset ph n RRun)
                                      | None => None end
                         | None => None end
                     | _ => None end
        | RWait _ _ => None
        end in
      match l with
      | OInsert _ | ODispose _ => option_map (fun g => (g, ph)) (st l)
      | OReset n | OReact n _ | ORestart n => if is_run (ph n) then option_map (fun g => (g, ph)) (st l) else None
      | LBegin n | LStep n | LDivert n | LLeave n | LUndo n | LRetireChild n | LUnloaded n | LRemove n => core_n n
      end
  | RRewind n ks =>
      match fibers ΣL γ n, ph n with
      | Some f, RRun =>
          match parent ΣL f with
          | None =>
              if rtotf (rprog base (comp ΣL f)) then
                match st (LDivert n), st (LLeave n) with
                | Some g, _ | None, Some g => Some (g, rset ph n (RRew ks))
                | None, None => None
                end
              else None
          | _ => None
          end
      | _, _ => None
      end
  | RDone n =>
      match fibers ΣL γ n, ph n with
      | Some f, RRew ks =>
          match life ΣL f with
          | Unloading _ acc w None =>
              if rkept ks acc then
                let c := comp ΣL f in
                let c' := (fst c, snd c ++ ks) in
                let w' := rwdrop ks w in
                match rwalk γ (deps ΣL (rprog base c')) w' (body ΣL (rprog base c')) (rev acc) with
                | Some P => Some (set_comp γ n f c' (Loading ΣL P acc w'), rset ph n (RWait c ks))
                | None => None
                end
              else None
          | _ => None
          end
      | _, _ => None
      end
  | RResume n =>
      match fibers ΣL γ n, ph n with
      | Some f, RWait c ks =>
          match life ΣL f, disposed ΣL f with
          | Loading _ P acc w, false =>
              match resolve ΣL γ (deps ΣL (rprog base c)) with
              | Some t => if view_eqb (rwdrop ks t) w
                          then Some (set_comp γ n f c (Loading ΣL P acc t), rset ph n RRun) else None
              | None => None
              end
          | _, _ => None
          end
      | _, _ => None
      end
  | RGiveUp n restart =>
      match ph n with
      | RWait c _ => option_map (fun g => (g, rset ph n (RGive c))) (st (if restart then ORestart n else LDivert n))
      | _ => None
      end
  | RDeeper n ks' =>
      match fibers ΣL γ n, ph n with
      | Some f, RGive c =>
          let fc := comp ΣL f in
          let ks := skipn (length (snd c)) (snd fc) in
          if Nat.eqb (fst fc) (fst c) && list_eqb (firstn (length (snd c)) (snd fc)) (snd c) then
            match life ΣL f with
            | Unloading _ acc w None =>
                let ok := match ks' with [] => false | _ => true end
                          && forallb (fun k => kmem Nat.eq_dec k (deps ΣL (rprog base c)) && negb (kmem Nat.eq_dec k ks)) ks'
                          && rkept ks' acc in
                if ok then
                  let c'' := (fst c, snd c ++ ks ++ ks') in
                  let w' := rwdrop ks' w in
                  match rwalk γ (deps ΣL (rprog base c'')) w' (body ΣL (rprog base c'')) (rev acc) with
                  | Some P => Some (set_comp γ n f c'' (Loading ΣL P acc w'), rset ph n (RWait c (ks ++ ks')))
                  | None => None
                  end
                else None
            | _ => None
            end
          else None
      | _, _ => None
      end
  end.

(** What can still move where rt.js has settled, as (fiber, kind): 0 a lifecycle label of a fiber in
    [PRun]; 1 a fiber rewinding or giving up; 2 a waiting fiber that can resume; 3 a waiting fiber whose
    kept view changed ([LDivert], the start of [es_give]). Giving up by [ORestart] is always possible and
    is an orchestration, so it does not count. *)
Definition rmoves (base : nat -> RComp) (γ : RState) (ph : RPh) : list (nat * nat) :=
  flat_map (fun n =>
    match ph n with
    | RRun => if existsb (fun l => match rstep base γ l with Some _ => true | None => false end) (lifecycle_labels n)
              then [(n, 0)] else []
    | RRew _ | RGive _ => [(n, 1)]
    | RWait _ _ =>
        (if match restep base γ ph (RResume n) with Some _ => true | None => false end then [(n, 2)] else [])
        ++ (if match rstep base γ (LDivert n) with Some _ => true | None => false end then [(n, 3)] else [])
    end) (names ΣL γ).

Definition rinit : RState := init ΣL.

(** The binding of [k]: its owner and its contributions. *)
Definition rbinding (γ : RState) (k : nat) : option (nat * list nat) :=
  match binds ΣL γ k with
  | Some b => Some (owner ΣL b, (bst ΣL b : St ΣL))
  | None => None
  end.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory "difftest/rewind".
Extraction "calculus.ml"
  rinit rstep restep rmoves rput rread rprovide rspawn rdone rfail rcomp rbinding rph0
  fibers binds next life comp parent disposed acc_of.
