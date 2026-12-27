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
    still unloading and is not disposed; it may be a child, provide keys
    and hold spawn items (Catch.v from 2026-12-27), and it keeps its
    parent. The program it goes on with is computed by [cwalk], which
    follows the body of [alt c j] along the kept items, oldest first,
    checking for each what [Tr] and [Corr] ask of it: for an operation, an
    operation on the item's key, the key declared and resolved in the view
    to the item's pid, or else provided by an older kept item, the
    operation logged, the provision with an initial state; for a
    provision, a [PProvide] of its key whose state is the provision's
    initial state; for a spawn item, a [PSpawn] of the child's component.
    That a computed program is one the premise allows is not proved here.
    [CHome n] is [cs_home], for a root or a child: rt.js loads a fiber's
    body from the start, choice points and all, so the replay takes it
    before every [LBegin] of a fiber not at home.

    Spawn. [TSpawn c P] spawns base component [c] with no handler taken,
    so a spawned child may itself catch.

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
| TSpawn (c : nat) (P : TProg)
| TTry (j : nat) (b h rest : TProg).

Fixpoint tres (sw : list nat) (p : TProg) (k : RProg) : RProg :=
  match p with
  | TDone => k
  | TFail => PFail (Σ := ΣL)
  | TPut key v P => POp (Σ := ΣL) key (ROn v) (fun _ => tres sw P k)
  | TRead key P => POp (Σ := ΣL) key RRead (fun _ => tres sw P k)
  | TProvide key P => PProvide (Σ := ΣL) key (@nil nat) (tres sw P k)
  | TSpawn c P => PSpawn (Σ := ΣL) (c, []) (tres sw P k)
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

Definition rc_eqb (a b : RC) : bool :=
  Nat.eqb (fst a) (fst b) && (if list_eq_dec Nat.eq_dec (snd a) (snd b) then true else false).

(** [Corr]'s [co_op] for a key not declared: an older kept item provides it. *)
Definition prov_in (k p : nat) (older : list RUndo) : bool :=
  existsb (fun u => match u with UProv _ k' p' => Nat.eqb k k' && Nat.eqb p p' | _ => false end) older.

(** [older]: the kept items already walked, newest first. *)
Fixpoint cwalk (γ : RState) (ds : list nat) (w : RView) (P : RProg) (older items : list RUndo) : option RProg :=
  match items with
  | [] => Some P
  | (UOp _ k p t _ as u) :: rest =>
      match P with
      | POp k' a κ =>
          let logged := match oplog ΣL γ t with Some a' => rop_eqb a' a | None => false end in
          let init := match inilog ΣL γ p with Some _ => true | None => false end in
          let res := if kmem Nat.eq_dec k ds then onat_eqb (lookup_view Nat.eq_dec k w) (Some p) else prov_in k p older in
          if Nat.eqb k k' && res && logged && init
          then cwalk γ ds w (κ tt) (u :: older) rest
          else None
      | _ => None
      end
  | (UProv _ k p as u) :: rest =>
      match P with
      | PProvide k' s P' =>
          match inilog ΣL γ p with
          | Some s0 => if Nat.eqb k k' && (if list_eq_dec Nat.eq_dec s0 s then true else false)
                       then cwalk γ ds w P' (u :: older) rest else None
          | None => None
          end
      | _ => None
      end
  | (USpawn _ m as u) :: rest =>
      match P with
      | PSpawn c' P' =>
          let same := match fibers ΣL γ m with Some fm => rc_eqb (comp ΣL fm) c' | None => true end in
          if same then cwalk γ ds w P' (u :: older) rest else None
      | _ => None
      end
  end.

Inductive CLabel : Type :=
| CL (ℓ : @Label RC)
| CCatch (n j : nat)
| CHome (n : nat).

Definition ccatch (base : nat -> Base) (γ : RState) (ℓ : CLabel) : option RState :=
  match ℓ with
  | CL l => cstep base γ l
  | CCatch n j =>
      match fibers ΣL γ n with
      | Some f =>
          match life ΣL f, disposed ΣL f with
          | Unloading _ acc w (Some _), false =>
              let c' := calt (comp ΣL f) j in
              match cwalk γ (deps ΣL (cprog base c')) w (body ΣL (cprog base c')) [] (rev acc) with
              | Some P => Some (set_fiber ΣL γ n (mkFiber ΣL c' (parent ΣL f) false (Loading ΣL P acc w)))
              | None => None
              end
          | _, _ => None
          end
      | None => None
      end
  | CHome n =>
      match fibers ΣL γ n with
      | Some f =>
          match life ΣL f with
          | Inactive _ z =>
              Some (set_fiber ΣL γ n (mkFiber ΣL (fst (comp ΣL f), []) (parent ΣL f) (disposed ΣL f) (Inactive ΣL z)))
          | _ => None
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
