(** * Local catch as a reference for edsl/runtime/rt.js

    An executable form of [theories/Ext/Catch.v]'s extended step [CStep],
    under the core rules, at the service of [ExtractRewind.v]
    (contributions and a read with the identity inverse).

    Programs with choice points. A base component's body is a [TProg]:
    the core instructions plus [TTry j body handler rest], choice point
    [j]. A component of the table is a pair [(i, sw)]: base component [i]
    with the choice points in [sw] switched to their handlers. Its core
    body resolves every choice point to its body, or to its handler when
    switched, either way followed by [rest] ([tres], written with a
    continuation so that it is structural). [alt (i, sw) j = (i, j :: sw)],
    so [Hdeps] and [Hprovs] hold by definition; [home (i, sw) = (i, [])].

    The catch. [CCatch n j] is [cs_catch]: the fiber has failed and is
    still unloading, is not disposed, is a root, provides nothing and holds
    no spawn items; the program it goes on with is computed by [cwalk],
    which follows the body of [alt c j] along the kept items, oldest first,
    checking for each what [Tr] and [Corr] ask of it (as [rwalk] in
    [ExtractRewind.v]: an operation on the item's key, the key declared and
    resolved in the view to the item's pid, the operation logged, the
    provision with an initial state). That a computed program is one the
    premise allows is not proved here. [CHome n] is [cs_home]: rt.js
    loads a fiber's body from the start, choice points and all, so the
    replay takes it before every [LBegin] of a fiber not at home.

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
Definition RFiber := @Fiber nat ΣL RC.
Definition RView := list (nat * nat).

(** Bodies with choice points *)
Inductive TProg : Type :=
| TDone
| TFail
| TPut (k v : nat) (P : TProg)
| TRead (k : nat) (P : TProg)
| TProvide (k : nat) (P : TProg)
| TTry (j : nat) (b h rest : TProg).

Fixpoint tres (sw : list nat) (p : TProg) (k : RProg) : RProg :=
  match p with
  | TDone => k
  | TFail => PFail (Σ := ΣL)
  | TPut key v P => POp (Σ := ΣL) key (ROn v) (fun _ => tres sw P k)
  | TRead key P => POp (Σ := ΣL) key RRead (fun _ => tres sw P k)
  | TProvide key P => PProvide (Σ := ΣL) key (@nil nat) (tres sw P k)
  | TTry j b h rest =>
      let k' := tres sw rest k in
      if kmem Nat.eq_dec j sw then tres sw h k' else tres sw b k'
  end.

Record Base : Type := mkBase { bdeps : list nat; bprovs : list nat; bbody : TProg }.

Definition cprog (base : nat -> Base) (c : RC) : RComp :=
  let b := base (fst c) in mkComponent (bdeps b) (bprovs b) (tres (snd c) (bbody b) (PDone (Σ := ΣL))) [].

Definition calt (c : RC) (j : nat) : RC := (fst c, j :: snd c).

Definition cstep (base : nat -> Base) (γ : RState) (ℓ : @Label RC) : option RState :=
  step Nat.eq_dec ΣL (cprog base) γ ℓ.

Definition rop_eqb (a b : ROp) : bool :=
  match a, b with
  | ROn x, ROn y => Nat.eqb x y
  | RRead, RRead => true
  | _, _ => false
  end.

Definition onat_eqb (a b : option nat) : bool :=
  match a, b with Some x, Some y => Nat.eqb x y | None, None => true | _, _ => false end.

Fixpoint cwalk (γ : RState) (ds : list nat) (w : RView) (P : RProg) (items : list RUndo) : option RProg :=
  match items with
  | [] => Some P
  | UOp _ k p t _ :: rest =>
      match P with
      | POp k' a κ =>
          let logged := match oplog ΣL γ t with Some a' => rop_eqb a' a | None => false end in
          let init := match inilog ΣL γ p with Some _ => true | None => false end in
          if Nat.eqb k k' && kmem Nat.eq_dec k ds && onat_eqb (lookup_view Nat.eq_dec k w) (Some p) && logged && init
          then cwalk γ ds w (κ tt) rest
          else None
      | _ => None
      end
  | _ => None
  end.

Definition cnosp (acc : list RUndo) : bool :=
  forallb (fun u => match u with USpawn _ _ => false | _ => true end) acc.

Inductive CLabel : Type :=
| CL (ℓ : @Label RC)
| CCatch (n j : nat)
| CHome (n : nat).

Definition set_comp (γ : RState) (n : nat) (c : RC) (l : @Life nat ΣL RC) : RState :=
  set_fiber ΣL γ n (mkFiber ΣL c None false l).

Definition ccatch (base : nat -> Base) (γ : RState) (ℓ : CLabel) : option RState :=
  match ℓ with
  | CL l => cstep base γ l
  | CCatch n j =>
      match fibers ΣL γ n with
      | Some f =>
          match life ΣL f, disposed ΣL f, parent ΣL f, provs ΣL (cprog base (comp ΣL f)) with
          | Unloading _ acc w (Some _), false, None, [] =>
              if cnosp acc then
                let c' := calt (comp ΣL f) j in
                match cwalk γ (deps ΣL (cprog base c')) w (body ΣL (cprog base c')) (rev acc) with
                | Some P => Some (set_comp γ n c' (Loading ΣL P acc w))
                | None => None
                end
              else None
          | _, _, _, _ => None
          end
      | None => None
      end
  | CHome n =>
      match fibers ΣL γ n with
      | Some f =>
          match life ΣL f, parent ΣL f with
          | Inactive _ z, None =>
              Some (set_fiber ΣL γ n (mkFiber ΣL (fst (comp ΣL f), []) None (disposed ΣL f) (Inactive ΣL z)))
          | _, _ => None
          end
      | None => None
      end
  end.

(** Where rt.js has settled: the fibers that can still take a lifecycle label. *)
Definition cmoves (base : nat -> Base) (γ : RState) : list nat :=
  filter (fun n => existsb (fun l => match cstep base γ l with Some _ => true | None => false end) (lifecycle_labels n))
    (names ΣL γ).

Definition cinit : RState := init ΣL.

Definition cbinding (γ : RState) (k : nat) : option (nat * list nat) :=
  match binds ΣL γ k with
  | Some b => Some (owner ΣL b, (bst ΣL b : St ΣL))
  | None => None
  end.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory "difftest/catch".
Extraction "calculus.ml"
  cinit ccatch cmoves mkBase TDone cbinding fibers binds next life comp parent disposed acc_of.
