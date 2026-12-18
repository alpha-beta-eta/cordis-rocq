(** * A group whose members are its spawned children (docs/EXTENSIONS.md, section 2.6)

    The strict nested reading of a group: the members are spawned
    children of the group's fiber, and the group's keyed diff removes a
    member from the middle of the accumulator and spawns new ones on top.
    A member may itself be a group, to the depth the admissible lists allow.

    - A family of group components [G l]: the body of [G l] spawns the
      members [l] in order, then is done. All of them share deps, provs
      and handlers ([HG], for the admissible lists [Adm l] only). [Adm] is
      the caller's, and must be stratified: the rank obligation [Hrank]
      puts a group below its members, so [G] cannot be a group on every
      list ([G []], [G [G []]], ... would descend forever). Every group
      step lands on admissible lists.
    - [Detach] (member at position [j] of an Active group fiber [n]): the
      child is disposed and leaves the group in one step. Its [USpawn]
      item is removed from the accumulator, its parent becomes [None] (an
      orphan root, retired, that unloads on its own and that nobody waits
      for), and the group's component becomes [G (remn j l)]. This is
      upstream Cordis, where a disposed effect leaves its owner's list at
      once (cordis#305).
    - [Adopt]: spawn a new member [c] on top of an Active, live group's
      accumulator, as [O-React] does, and switch to [G (l ++ [c])].
    - [Up]: when the group is a member of another group, its parent's
      member list names its old component; the step then retags every
      ancestor up to the root, each to its list with the child's new
      component in the child's place. Every ancestor must be an Active
      group. The configuration of a nested group lives in its parent's.

    So every group's accumulator stays the ideal trace of its current
    body. What is proved:
    - [detach_invH], [adopt_invH]: the step at the group keeps the core
      invariants except the two checks the group's parent makes of it,
      which see the group's old component ([PInvH], the invariant with a
      hole); [retag_inv]: retagging the parent moves the hole up;
      [pinvh_root]: at a root it is empty. So [detach_inv], [adopt_inv]:
      a group step keeps [PInv] (so [SInv]: TInv, ProvideInv, GF, INV;
      and the episode invariant [EPInv]) and [SLInv]. The core's
      invariant suffices: no table with extra handlers and no base map
      ([ProjEpisode.v]) is needed, since every component a parent
      checks is kept exact.
    - [GLedger]: the core's root ledger ([Dynamic.Ledger]), recording the
      current component of each inserted root, and allowing extra roots
      that are retired (orphans).
    - [nested_agree], [nested_static]: executions with orchestration
      inputs, group steps and lifecycle steps in any interleaving, that
      end quiet with no failed fiber, agree up to renaming when their
      surviving roots have the same current components in the same
      order; in particular with loading those components from scratch.
    - [greconcile], [nested_complete]: the keyed diff of a group to a new
      list [L], each input carrying the path as the previous one left it, (keep the first member of each wanted component, detach
      the others, adopt what is missing) is complete once issued: the
      final state agrees with loading from scratch, where the group is
      [G (kept ++ N)]: its surviving members in their old order, then the
      new ones ([reconcile_perm]: a permutation of [L]).
    - [grun], [grun_sound]: concrete executions checked by computation;
      [Ext/NestedEx.v] runs a two-step reconciliation of a group nested in
      a group and applies [nested_complete] to it.

    Not covered: relating [G (kept ++ N)] to [G L] (different spawn
    orders); reconciling a group with an ancestor that is not an Active
    group (for instance a group spawned by an ordinary component, whose
    body cannot change); moving a live fiber from one group to another
    (cordis#370): see docs/EXTENSIONS.md, section 2.6. *)
From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic.
From Cordis Require Import Ext.Reconcile.
Import ListNotations.

(** ** Lists *)
Section Lists.
  Context {A : Type}.

  (** Remove the element at position [j]. *)
  Fixpoint remn (j : nat) (l : list A) : list A :=
    match l, j with
    | [], _ => []
    | _ :: l', 0 => l'
    | a :: l', S j' => a :: remn j' l'
    end.

  Lemma remn_in j l x : In x (remn j l) -> In x l.
  Proof.
    revert j; induction l as [|a l IH]; intros [|j] H; cbn in H; [destruct H | destruct H | right; exact H |].
    destruct H as [<-|H]; [left; reflexivity | right; exact (IH j H)].
  Qed.

  Lemma remn_nodup j l : NoDup l -> NoDup (remn j l).
  Proof.
    revert j; induction l as [|a l IH]; intros [|j] N; cbn; try constructor; inversion N; subst; auto.
    intros Hin; apply (remn_in j) in Hin; contradiction.
  Qed.

  Lemma remn_neq j l a x : NoDup l -> nth_error l j = Some a -> In x (remn j l) -> x <> a.
  Proof.
    revert j; induction l as [|b l IH]; intros [|j] N E H; cbn in E, H; try discriminate.
    - injection E as ->; apply NoDup_cons_iff in N as [Nb _]; intros ->; contradiction.
    - apply NoDup_cons_iff in N as [Nb N]; destruct H as [<-|H].
      + intros ->; apply Nb; exact (nth_error_In _ _ E).
      + exact (IH j N E H).
  Qed.

  Lemma remn_keep j l a x : nth_error l j = Some a -> In x l -> x <> a -> In x (remn j l).
  Proof.
    revert j; induction l as [|b l IH]; intros [|j] E H Hne; cbn in E |- *; try discriminate.
    - injection E as ->; destruct H as [<-|H]; [contradiction | exact H].
    - destruct H as [<-|H]; [left; reflexivity | right; exact (IH j E H Hne)].
  Qed.

  Lemma remn_mid (pre suf : list A) a : remn (length pre) (pre ++ a :: suf) = pre ++ suf.
  Proof. induction pre as [|b pre IH]; cbn; [reflexivity | f_equal; exact IH]. Qed.

  Lemma remn_len j l : j < length l -> length (remn j l) = pred (length l).
  Proof.
    revert j; induction l as [|a l IH]; intros [|j] H; cbn in H |- *; try lia.
    rewrite IH by lia; destruct l; cbn in *; lia.
  Qed.

  Lemma remn_le j l : length (remn j l) <= length l.
  Proof. revert j; induction l as [|a l IH]; intros [|j]; cbn; try lia; specialize (IH j); lia. Qed.

  (** Replace the element at position [i]. *)
  Fixpoint upd_nth (i : nat) (x : A) (l : list A) : list A :=
    match l, i with
    | [], _ => []
    | _ :: l', 0 => x :: l'
    | a :: l', S i' => a :: upd_nth i' x l'
    end.

  Lemma upd_nth_len i x l : length (upd_nth i x l) = length l.
  Proof. revert i; induction l as [|a l IH]; intros [|i]; cbn; auto. Qed.

  Lemma upd_nth_same i x l : i < length l -> nth_error (upd_nth i x l) i = Some x.
  Proof. revert i; induction l as [|a l IH]; intros [|i] H; cbn in *; try lia; auto; apply IH; lia. Qed.

  Lemma upd_nth_other i j x l : i <> j -> nth_error (upd_nth i x l) j = nth_error l j.
  Proof.
    revert i j; induction l as [|a l IH]; intros [|i] [|j] H; cbn; try reflexivity; try congruence.
    apply IH; congruence.
  Qed.

  Lemma upd_nth_twice i x y l : upd_nth i y (upd_nth i x l) = upd_nth i y l.
  Proof. revert i; induction l as [|a l IH]; intros [|i]; cbn; f_equal; auto. Qed.

  Lemma upd_nth_app1 i x l1 l2 : i < length l1 -> upd_nth i x (l1 ++ l2) = upd_nth i x l1 ++ l2.
  Proof. revert i; induction l1 as [|a l1 IH]; intros [|i] H; cbn in *; try lia; auto; f_equal; apply IH; lia. Qed.
End Lists.

Lemma remn_map {A B} (g : A -> B) j l : remn j (map g l) = map g (remn j l).
Proof. revert j; induction l as [|a l IH]; intros [|j]; cbn; auto; f_equal; auto. Qed.

Lemma remn_f2 {A B} (R : A -> B -> Prop) j l1 l2 :
  Forall2 R l1 l2 -> Forall2 R (remn j l1) (remn j l2).
Proof.
  intros H; revert j; induction H as [|x y l1 l2 Hxy H IH]; intros [|j]; cbn; auto.
Qed.

Lemma f2_rev' {A B} (R : A -> B -> Prop) l1 l2 : Forall2 R l1 l2 -> Forall2 R (rev l1) (rev l2).
Proof.
  intros H; induction H as [|x y l1 l2 Hxy H IH]; cbn; [constructor|].
  apply Forall2_app; [exact IH | constructor; [exact Hxy | constructor]].
Qed.

Lemma f2_in_r {A B} (R : A -> B -> Prop) l1 l2 x : Forall2 R l1 l2 -> In x l1 -> exists y, In y l2 /\ R x y.
Proof.
  intros H; induction H as [|a b l1 l2 Hab H IH]; intros Hin; [destruct Hin|].
  destruct Hin as [<-|Hin]; [exists b; split; [left; reflexivity | exact Hab]|].
  destruct (IH Hin) as (y & Hy & R'); exists y; split; [right; exact Hy | exact R'].
Qed.

Lemma f2_mono {A B} (R R' : A -> B -> Prop) l1 l2 :
  (forall x y, In x l1 -> R x y -> R' x y) -> Forall2 R l1 l2 -> Forall2 R' l1 l2.
Proof.
  intros Hi H; induction H as [|a b l1 l2 Hab H IH]; constructor.
  - exact (Hi a b (or_introl eq_refl) Hab).
  - apply IH; intros x y Hx; exact (Hi x y (or_intror Hx)).
Qed.

Lemma nth_map_inv {A B} (g : A -> B) (ginj : forall x y, g x = g y -> x = y) l j x :
  nth_error (map g l) j = Some (g x) -> nth_error l j = Some x.
Proof.
  rewrite nth_error_map; destruct (nth_error l j); cbn; intros E; [injection E as E; f_equal; exact (ginj _ _ E) | discriminate].
Qed.

Section Nested.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation Label := (@Label C).
  Local Notation Input := (@Input C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation inilog := (inilog Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation fprovs := (fprovs Σ prog).
  Local Notation fdeps := (fdeps Σ prog).
  Local Notation UPU := (UPU Σ).
  Local Notation USpawn := (@USpawn K Σ).
  Local Notation UProv := (@UProv K Σ).
  Local Notation TSpawn := (@TSpawn K Σ C).
  Local Notation Tr := (Tr K_eq_dec Σ prog).
  Local Notation Corr := (Corr K_eq_dec Σ prog).
  Local Notation CompAt := (@CompAt K Σ C).
  Local Notation spawns := (@spawns K Σ).
  Local Notation Spawns := (Spawns Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).

  (** ** Groups *)
  Fixpoint gbody (l : list C) : Prog :=
    match l with [] => PDone | c :: l' => PSpawn c (gbody l') end.

  Variable Kb : nat.
  Variable G : list C -> C.
  (** The member lists a group may have: [HG] speaks only of them, and
      every group step must land in one. Closing it under detaching,
      adopting and retagging is the caller's choice; [Hrank] forces it to
      be stratified (a group's members rank above it). *)
  Variable Adm : list C -> Prop.
  (* [gprovs] is forced empty as soon as some [Adm l] holds: [gbody l]
     has no [PProvide], and [Total] asks each declared key to be provided
     on every path to [Done] (docs/review/review2/checks/ext/q6.v). *)
  Variables (gdeps gprovs : list K) (greacts : list C).
  Hypothesis HG : forall l, Adm l -> prog (G l) = mkComponent gdeps gprovs (gbody l) greacts.

  Lemma G_body l : Adm l -> cbody (G l) = gbody l.
  Proof. intros H; rewrite (HG l H); reflexivity. Qed.

  Lemma G_provs l : Adm l -> cprovs (G l) = gprovs.
  Proof. intros H; rewrite (HG l H); reflexivity. Qed.

  Lemma G_deps l : Adm l -> cdeps (G l) = gdeps.
  Proof. intros H; rewrite (HG l H); reflexivity. Qed.

  Lemma gbody_spawnin c l : In c l -> SpawnIn Σ c (gbody l).
  Proof.
    induction l as [|a l IH]; intros H; [destruct H|]; cbn.
    destruct H as [<-|H]; [apply spi_here | apply spi_spawn; exact (IH H)].
  Qed.

  Lemma member_spawns l c : Adm l -> In c l -> Spawns (G l) c.
  Proof. intros Hl H; left; rewrite (G_body l Hl); exact (gbody_spawnin c l H). Qed.


  (** ** The trace of a group's body *)
  Lemma tr_g_inv c l ρ evs P :
    cbody c = gbody l -> Tr c ρ evs P ->
    exists pre suf, l = pre ++ suf /\ P = gbody suf /\ evs = map TSpawn (rev pre).
  Proof.
    intros Hc H; induction H as [|evs k a κ s0 s1 s' g o T IH R Rp X|evs k s P T IH|evs c' P T IH].
    - exists [], l; auto.
    - destruct IH as (pre & suf & -> & E & _); destruct suf; discriminate.
    - destruct IH as (pre & suf & -> & E & _); destruct suf; discriminate.
    - destruct IH as (pre & suf & -> & E & Ee).
      destruct suf as [|x suf]; [discriminate|]; cbn in E; injection E as Ex Ep; subst x P.
      exists (pre ++ [c']), suf; rewrite <- app_assoc; split; [reflexivity|]; split; [reflexivity|].
      rewrite rev_app_distr, Ee; reflexivity.
  Qed.

  Lemma tr_g c l ρ pre suf :
    cbody c = gbody l -> l = pre ++ suf -> Tr c ρ (map TSpawn (rev pre)) (gbody suf).
  Proof.
    intros Hc; revert suf; induction pre as [|x pre IH] using rev_ind; intros suf E.
    - cbn in E |- *; subst l; rewrite <- Hc; apply tr_nil.
    - rewrite rev_app_distr; cbn [rev app map].
      apply tr_spawn; change (PSpawn x (gbody suf)) with (gbody (x :: suf)).
      apply IH; rewrite E, <- app_assoc; reflexivity.
  Qed.

  Lemma corr_sp_inv (γ : State) c w acc L :
    Corr γ c w acc (map TSpawn L) -> exists ms, acc = map USpawn ms /\ Forall2 (CompAt γ) ms L.
  Proof.
    revert acc; induction L as [|x L IH]; intros acc H; cbn in H.
    - inversion H; subst; exists []; split; [reflexivity | constructor].
    - inversion H as [|? ? ? ? ? ? ? ? ? ? E|? ? ? ? ? ? ? E|m c' acc' evs' H' Hc E1 E2]; subst.
      destruct (IH acc' H') as (ms & -> & F).
      exists (m :: ms); split; [reflexivity | constructor; [exact Hc | exact F]].
  Qed.

  Lemma corr_sp (γ : State) c w ms L :
    Forall2 (CompAt γ) ms L -> Corr γ c w (map USpawn ms) (map TSpawn L).
  Proof. intros H; induction H as [|m c' ms L Hc H IH]; cbn; [apply co_nil | apply co_spawn; assumption]. Qed.

  Local Notation PInv := (PInv K_eq_dec Σ prog Kb).
  Local Notation SInv := (SInv K_eq_dec Σ prog Kb).
  Local Notation SLInv := (SLInv Σ).

  (** An Active group's accumulator holds one spawn item per member,
      newest first. *)
  Lemma grp_acc (γ : State) n f acc w l :
    PInv γ -> fibers γ n = Some f -> life f = Active Σ acc w -> fcomp f = G l -> Adm l ->
    exists ms, acc = map USpawn ms /\ Forall2 (CompAt γ) ms (rev l).
  Proof.
    intros P Hn Hl Hc Hk.
    pose proof (p_e _ _ _ _ _ P n f Hn) as E; rewrite Hl in E; destruct E as (evs & T & Co).
    rewrite Hc in T, Co.
    destruct (tr_g_inv _ l _ _ _ (G_body l Hk) T) as (pre & suf & El & Es & Ee).
    destruct suf; [|discriminate]; rewrite app_nil_r in El; subst pre evs.
    exact (corr_sp_inv γ _ w acc _ Co).
  Qed.

  (** ** What the core invariants say about children *)

  Lemma child_parent (γ : State) x fx y fy :
    SInv γ -> fibers γ x = Some fx -> In (USpawn y) (acc_of (life fx)) -> fibers γ y = Some fy ->
    parent fy = Some x.
  Proof.
    intros SI Hx Hin Hy; exact (t_so _ _ _ _ _ (c0_t _ _ _ _ _ (s_c _ _ _ _ _ SI)) x fx y fy Hx Hin Hy).
  Qed.

  Lemma child_ne (γ : State) x fx y fy :
    SInv γ -> SLInv γ -> fibers γ x = Some fx -> In (USpawn y) (acc_of (life fx)) -> fibers γ y = Some fy ->
    x < y.
  Proof.
    intros SI SL Hx Hin Hy; exact (sl_par _ _ SL y fy x Hy (child_parent γ x fx y fy SI Hx Hin Hy)).
  Qed.

  (** ** Changing one fiber: what [WF] reads *)
  Lemma wf_regroup (γ : State) n f f' :
    WF γ -> fibers γ n = Some f ->
    fprovs f' = fprovs f -> fdeps f' = fdeps f -> (parent f' = parent f \/ parent f' = None) ->
    is_installed (life f') = is_installed (life f) -> view_of (life f') = view_of (life f) ->
    (forall m, In (USpawn m) (acc_of (life f')) -> In (USpawn m) (acc_of (life f))) ->
    (forall x fx, fibers γ x = Some fx -> parent fx = Some n -> In (USpawn x) (acc_of (life f'))) ->
    (forall k p, In (UProv k p) (acc_of (life f')) <-> In (UProv k p) (acc_of (life f))) ->
    (UPU (acc_of (life f)) -> UPU (acc_of (life f'))) ->
    WF (set_fiber Σ γ n f').
  Proof.
    intros W Hn HPv HDp HPa HI HV HS HCh HUp HUU.
    assert (Lk : forall m fm, fibers (set_fiber Σ γ n f') m = Some fm ->
              (m = n /\ fm = f') \/ (m <> n /\ fibers γ m = Some fm))
      by (intros m fm H; (cbn in H; unfold fupd in H; destruct (Nat.eqb_spec m n) as [->|Hne]; [injection H as <-; left; auto | right; auto])).
    assert (Lk' : forall m fm, fibers γ m = Some fm -> m <> n -> fibers (set_fiber Σ γ n f') m = Some fm).
    { intros m fm H Hne; cbn; unfold fupd; rewrite (proj2 (Nat.eqb_neq m n) Hne); exact H. }
    assert (Ln : fibers (set_fiber Σ γ n f') n = Some f') by (cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity).
    (* the fiber at the name of an old one keeps what [WF] reads of it *)
    assert (Prv : forall m fm, fibers (set_fiber Σ γ n f') m = Some fm ->
              exists fm0, fibers γ m = Some fm0 /\ fprovs fm = fprovs fm0 /\ fdeps fm = fdeps fm0 /\
                is_installed (life fm) = is_installed (life fm0) /\ view_of (life fm) = view_of (life fm0)).
    { intros m fm H; destruct (Lk m fm H) as [[-> ->]|[_ H0]]; [exists f; auto | exists fm; auto]. }
    destruct W as [W1 W2 W3 W4 W5 W6 W7 W8 W9 W10]; split; cbn [next binds set_fiber with_fibers].
    - intros m fm H; destruct (Lk m fm H) as [[-> _]|[_ H0]]; eauto.
    - exact W2.
    - intros m fm q H Hq; destruct (Lk m fm H) as [[-> ->]|[_ H0]]; [exact (W3 n f q Hn (HS q Hq)) | eauto].
    - (* a child's parent *)
      assert (Par : forall x fx q, fibers γ x = Some fx -> parent fx = Some q ->
                exists fq, fibers (set_fiber Σ γ n f') q = Some fq /\ is_installed (life fq) = true /\
                  In (USpawn x) (acc_of (life fq))).
      { intros x fx q Hx Hq; destruct (W4 x fx q Hx Hq) as (fq & Hfq & Hiq & Hsq).
        destruct (Nat.eq_dec q n) as [->|Hne].
        - rewrite Hn in Hfq; injection Hfq as <-.
          exists f'; split; [exact Ln|]; split; [rewrite HI; exact Hiq | exact (HCh x fx Hx Hq)].
        - exists fq; split; [exact (Lk' q fq Hfq Hne) | split; assumption]. }
      intros m fm q H Hq; destruct (Lk m fm H) as [[-> ->]|[_ H0]].
      + destruct HPa as [HPa|HPa]; rewrite HPa in Hq; [exact (Par n f q Hn Hq) | discriminate].
      + exact (Par m fm q H0 Hq).
    - intros m1 m2 f1 f2 Hne H1 H2.
      destruct (Prv m1 f1 H1) as (g1 & G1 & P1 & _); destruct (Prv m2 f2 H2) as (g2 & G2 & P2 & _).
      rewrite P1, P2; exact (W5 m1 m2 g1 g2 Hne G1 G2).
    - intros m fm k p H Hin; destruct (Lk m fm H) as [[-> ->]|[_ H0]]; [rewrite HV in Hin|]; eauto.
    - intros m fm H Hi; destruct (Prv m fm H) as (fm0 & H0 & _ & D & I & V).
      rewrite D, V; rewrite I in Hi; exact (W7 m fm0 H0 Hi).
    - intros k b Hb; destruct (W8 k b Hb) as (fo & Ho & Hio & Hko & Huo).
      destruct (Nat.eq_dec (owner b) n) as [E|Hne].
      + rewrite E in Ho |- *; rewrite Hn in Ho; injection Ho as <-.
        exists f'; split; [exact Ln|]; split; [rewrite HI; exact Hio|]; split; [rewrite HPv; exact Hko|].
        apply HUp; exact Huo.
      + exists fo; split; [exact (Lk' _ fo Ho Hne) | auto].
    - intros m fm k p H Hin; destruct (Lk m fm H) as [[-> ->]|[_ H0]]; [apply HUp in Hin|]; eauto.
    - intros m fm H; destruct (Lk m fm H) as [[-> ->]|[_ H0]]; [apply HUU|]; eauto.
  Qed.

  Lemma wf_orphan (γ : State) m fm b :
    WF γ -> fibers γ m = Some fm -> WF (set_fiber Σ γ m (mkFiber Σ (fcomp fm) None b (life fm))).
  Proof.
    intros W Hm; apply (wf_regroup γ m fm); auto; try (right; reflexivity); try (intros; tauto).
    intros x fx Hx Hp; destruct (wf_parent _ _ _ _ W x fx m Hx Hp) as (fq & Hq & _ & Hs).
    rewrite Hm in Hq; injection Hq as <-; exact Hs.
  Qed.

  (** ** Spawn-only accumulators *)
  Lemma spawns_map ms : spawns (map USpawn ms) = ms.
  Proof. induction ms as [|m ms IH]; cbn; [reflexivity | f_equal; exact IH]. Qed.

  Lemma uops_spawns ms : @uops K Σ (map USpawn ms) = [].
  Proof. induction ms as [|m ms IH]; cbn; [reflexivity | exact IH]. Qed.

  Lemma uprov_spawns ms k p : ~ In (UProv k p) (map USpawn ms).
  Proof. intros H; apply in_map_iff in H as (m & E & _); discriminate. Qed.

  Lemma uop_spawns ms k p t g : ~ In (@UOp K Σ k p t g) (map USpawn ms).
  Proof. intros H; apply in_map_iff in H as (m & E & _); discriminate. Qed.

  Lemma upu_spawns ms : UPU (map USpawn ms).
  Proof.
    intros k p l1 l2 E; exfalso; apply (uprov_spawns ms k p); rewrite E.
    apply in_or_app; right; left; reflexivity.
  Qed.

  Lemma in_uspawns ms y : In (USpawn y) (map USpawn ms) <-> In y ms.
  Proof.
    split; [intros H; apply in_map_iff in H as (m & E & Hm); injection E as ->; exact Hm
           | intros H; apply in_map; exact H].
  Qed.

  (** The episode invariant read in another state with the same logs,
      where the children it names keep their components. *)
  Lemma epl_mono (δ δ' : State) c (l : Life) :
    epl K_eq_dec Σ prog δ c l -> inilog δ' = inilog δ -> oplog δ' = oplog δ ->
    (forall y, In (USpawn y) (acc_of l) -> forall fy', fibers δ' y = Some fy' ->
       exists fy, fibers δ y = Some fy /\ fcomp fy = fcomp fy') ->
    epl K_eq_dec Σ prog δ' c l.
  Proof.
    intros E Ei Eo Hc.
    assert (Rh : forall w k, rho K_eq_dec Σ δ w k = rho K_eq_dec Σ δ' w k)
      by (intros w k; unfold rho; rewrite Ei; reflexivity).
    unfold epl in E |- *.
    destruct l as [z|P acc w|acc w|acc w z]; try exact Logic.I;
      destruct E as (evs & T & C0); exists evs; split; try exact (tr_ext _ _ _ _ _ _ _ _ (Rh w) T);
      (apply (corr_mono _ _ _ δ δ' _ _ _ _ C0);
       [intros; rewrite Eo; reflexivity | intros; rewrite Ei; reflexivity | exact Hc]).
  Qed.

  Lemma ep_frame (γ δ : State) x fx :
    SInv γ -> EPInv K_eq_dec Σ prog γ -> fibers γ x = Some fx ->
    inilog δ = inilog γ -> oplog δ = oplog γ ->
    (forall y fy', fibers δ y = Some fy' -> y < next γ -> exists fy, fibers γ y = Some fy /\ fcomp fy = fcomp fy') ->
    epl K_eq_dec Σ prog δ (fcomp fx) (life fx).
  Proof.
    intros SI EP Hx Ei Eo Hc; apply (epl_mono γ δ _ _ (EP x fx Hx) Ei Eo).
    intros y Hin fy' Hy; exact (Hc y fy' Hy (wf_spawn_lt _ _ _ _ (sinv_wf _ _ _ _ _ SI) x fx y Hx Hin)).
  Qed.

  (** ** The invariant with a hole

      A group step changes a group's component. When the group is a
      member of another group, its parent's component still names the old
      one: [PInvH γ x c] is [PInv γ] where the two checks a parent makes of
      its child [x] ([SpawnProv], and [CompAt] in the parent's episode
      invariant) see [x] with component [c]. Retagging the parent
      ([retag_inv]) moves the hole one level up; at a root the hole is
      empty ([pinvh_root]). *)
  Definition setc (γ : State) x (fx : Fiber) c : State :=
    set_fiber Σ γ x (mkFiber Σ c (parent fx) (disposed fx) (life fx)).

  Definition SpawnProvH (γ : State) x c : Prop :=
    forall y fy m fm, fibers γ y = Some fy -> In (USpawn m) (acc_of (life fy)) -> fibers γ m = Some fm ->
      Spawns (fcomp fy) (if Nat.eqb m x then c else fcomp fm).

  Definition EPInvH (γ : State) x c : Prop :=
    forall fx, fibers γ x = Some fx -> forall m f, fibers γ m = Some f -> epl K_eq_dec Σ prog (setc γ x fx c) (fcomp f) (life f).

  Record PInvH (γ : State) (x : nat) (c : C) : Prop := {
    h_wf : WF γ;
    h_prov : Prov Σ prog γ;
    h_pu : PidUnique Σ γ;
    h_sp : SpawnProvH γ x c;
    h_lb : LoadBound Σ Kb γ;
    h_so : SpawnOwn Σ γ;
    h_pi : ProvideInv Σ prog γ;
    h_gf : forall m f, fibers γ m = Some f -> GF Σ prog γ f;
    h_inv : INV Σ γ;
    h_ep : EPInvH γ x c
  }.

  (** An Active group's accumulator against its trace, in any state. *)
  Lemma grp_acc_epl (δ : State) c acc w l :
    epl K_eq_dec Σ prog δ c (Active Σ acc w) -> cbody c = gbody l ->
    exists ms, acc = map USpawn ms /\ Forall2 (CompAt δ) ms (rev l).
  Proof.
    intros (evs & T & Co) Hb.
    destruct (tr_g_inv _ l _ _ _ Hb T) as (pre & suf & El & Es & Ee).
    destruct suf; [|discriminate]; rewrite app_nil_r in El; subst pre evs.
    exact (corr_sp_inv δ _ w acc _ Co).
  Qed.

  (** At a root the hole is empty. *)
  Lemma pinvh_root (γ : State) x c fx :
    PInvH γ x c -> fibers γ x = Some fx -> parent fx = None -> PInv γ.
  Proof.
    intros H Hx Px.
    assert (NC : forall y fy, fibers γ y = Some fy -> ~ In (USpawn x) (acc_of (life fy))).
    { intros y fy Hy Hin; rewrite (h_so _ _ _ H y fy x fx Hy Hin Hx) in Px; discriminate. }
    split; [split; [split; [split|]| |]|].
    - exact (h_wf _ _ _ H).
    - exact (h_prov _ _ _ H).
    - split; [exact (h_pu _ _ _ H)|].
      intros y fy m fm Hy Hin Hm; pose proof (h_sp _ _ _ H y fy m fm Hy Hin Hm) as S0.
      destruct (Nat.eqb_spec m x) as [->|]; [exfalso; exact (NC y fy Hy Hin) | exact S0].
    - exact (h_lb _ _ _ H).
    - exact (h_so _ _ _ H).
    - exact (h_pi _ _ _ H).
    - exact (h_gf _ _ _ H).
    - exact (h_inv _ _ _ H).
    - intros m f Hm; apply (epl_mono (setc γ x fx c) γ _ _ (h_ep _ _ _ H fx Hx m f Hm) eq_refl eq_refl).
      intros y Hin fy' Hy; destruct (Nat.eq_dec y x) as [->|Hne].
      + exfalso; exact (NC m f Hm Hin).
      + exists fy'; split; [cbn; unfold fupd; rewrite (proj2 (Nat.eqb_neq y x) Hne); exact Hy | reflexivity].
  Qed.

  (** ** Detaching a member *)
  Definition orphan (fm : Fiber) : Fiber := mkFiber Σ (fcomp fm) None true (life fm).

  Definition detach_st (γ : State) n (f : Fiber) m (fm : Fiber) l' (acc' : list Undo) (w : @View K) : State :=
    set_fiber Σ (set_fiber Σ γ m (orphan fm)) n (mkFiber Σ (G l') (parent f) (disposed f) (Active Σ acc' w)).

  (** [Detach γ n j l γ']: the group [n], Active as [G l], detaches the
      member at position [j] of [l] (oldest first). *)
  Inductive Detach (γ : State) (n j : nat) (l : list C) : State -> Prop :=
  | dt_intro f acc w m fm :
      fibers γ n = Some f -> life f = Active Σ acc w -> fcomp f = G l -> Adm l -> Adm (remn j l) ->
      nth_error (rev acc) j = Some (USpawn m) -> fibers γ m = Some fm ->
      Detach γ n j l (detach_st γ n f m fm (remn j l) (rev (remn j (rev acc))) w).

  Theorem detach_invH (γ γ' : State) n j l :
    PInv γ -> SLInv γ -> Detach γ n j l γ' -> PInvH γ' n (G l) /\ SLInv γ'.
  Proof.
    intros P SL D; destruct D as [f acc w m fm Hn Hl Hc Hk Hk2 Hj Hm].
    pose proof (p_s _ _ _ _ _ P) as SI; pose proof (p_e _ _ _ _ _ P) as EP.
    pose proof (sinv_wf _ _ _ _ _ SI) as W.
    pose proof (c0_t _ _ _ _ _ (s_c _ _ _ _ _ SI)) as TI.
    destruct (grp_acc γ n f acc w l P Hn Hl Hc Hk) as (ms & -> & F).
    assert (Hjm : nth_error (rev ms) j = Some m).
    { rewrite <- map_rev in Hj; exact (nth_map_inv USpawn ltac:(intros a b E; injection E; auto) _ _ _ Hj). }
    set (l' := remn j l).
    set (ms' := rev (remn j (rev ms))).
    assert (Eacc : rev (remn j (rev (map USpawn ms))) = map USpawn ms')
      by (unfold ms'; rewrite <- map_rev, remn_map, map_rev; reflexivity).
    rewrite Eacc.
    assert (Hk' : Adm l') by exact Hk2.
    assert (Hmin : In (USpawn m) (acc_of (life f))).
    { rewrite Hl; apply in_uspawns; apply in_rev; exact (nth_error_In _ _ Hjm). }
    assert (Pm : parent fm = Some n) by exact (child_parent γ n f m fm SI Hn Hmin Hm).
    assert (Hnm : n <> m) by (pose proof (child_ne γ n f m fm SI SL Hn Hmin Hm); lia).
    assert (ND : NoDup ms).
    { pose proof (sl_nodup _ _ SL n f Hn) as N; rewrite Hl in N; cbn [acc_of] in N; rewrite spawns_map in N; exact N. }
    assert (Kms : forall y, In y ms' <-> In y ms /\ y <> m).
    { intros y; unfold ms'; rewrite <- in_rev; split.
      - intros H; split; [apply in_rev; exact (remn_in _ _ _ H) | exact (remn_neq _ _ _ _ (NoDup_rev ND) Hjm H)].
      - intros [H Hne]; exact (remn_keep _ _ _ _ Hjm (proj1 (in_rev _ _) H) Hne). }
    (* members are other fibers than the group *)
    assert (Mne : forall y, In y ms -> y <> n).
    { intros y Hy E; subst y.
      assert (Hin : In (USpawn n) (acc_of (life f))) by (rewrite Hl; apply in_uspawns; exact Hy).
      pose proof (child_ne γ n f n f SI SL Hn Hin Hn); lia. }
    assert (F' : Forall2 (CompAt γ) ms' (rev l')).
    { unfold ms', l'; apply f2_rev', remn_f2.
      pose proof (f2_rev' _ _ _ F) as F2; rewrite rev_involutive in F2; exact F2. }
    set (f' := mkFiber Σ (G l') (parent f) (disposed f) (Active Σ (map USpawn ms') w)).
    set (γ' := detach_st γ n f m fm l' (map USpawn ms') w).
    assert (Lk : forall x, fibers γ' x =
              if Nat.eqb x n then Some f' else if Nat.eqb x m then Some (orphan fm) else fibers γ x)
      by (intros; reflexivity).
    assert (Lc : forall x fx, fibers γ' x = Some fx ->
              (x = n /\ fx = f') \/ (x = m /\ fx = orphan fm) \/ (x <> n /\ x <> m /\ fibers γ x = Some fx)).
    { intros x fx H; rewrite Lk in H; destruct (Nat.eqb_spec x n) as [->|Hxn]; [injection H as <-; auto|].
      destruct (Nat.eqb_spec x m) as [->|Hxm]; [injection H as <-; auto | right; right; auto]. }
    assert (Lo : forall x fx, fibers γ x = Some fx -> x <> n -> x <> m -> fibers γ' x = Some fx).
    { intros x fx H Hxn Hxm; rewrite Lk, (proj2 (Nat.eqb_neq x n) Hxn), (proj2 (Nat.eqb_neq x m) Hxm); exact H. }
    assert (Ln : fibers γ' n = Some f') by (rewrite Lk, Nat.eqb_refl; reflexivity).
    assert (Lm : fibers γ' m = Some (orphan fm)).
    { rewrite Lk, (proj2 (Nat.eqb_neq m n) (fun E => Hnm (eq_sym E))), Nat.eqb_refl; reflexivity. }
    (* components stay, but the group's *)
    assert (Cb : forall y fy', fibers γ' y = Some fy' -> y <> n -> exists fy, fibers γ y = Some fy /\ fcomp fy = fcomp fy').
    { intros y fy' Hy Hne; destruct (Lc y fy' Hy) as [[-> _]|[[-> ->]|(_ & _ & H)]]; [contradiction | exists fm; auto | exists fy'; auto]. }
    (* parents stay, but the orphan's *)
    assert (Pb : forall y fy', fibers γ' y = Some fy' -> y <> m -> exists fy, fibers γ y = Some fy /\ parent fy = parent fy').
    { intros y fy' Hy Hne; destruct (Lc y fy' Hy) as [[-> ->]|[[-> _]|(_ & _ & H)]]; [exists f; auto | contradiction | exists fy'; auto]. }
    (* a member of the new list is an untouched fiber *)
    assert (Mem : forall y, In y ms' -> fibers γ' y = fibers γ y).
    { intros y Hy; apply Kms in Hy as [Hy Hne]; rewrite Lk, (proj2 (Nat.eqb_neq y n) (Mne y Hy)), (proj2 (Nat.eqb_neq y m) Hne); reflexivity. }
    (* WF *)
    assert (W' : WF γ').
    { pose proof (wf_orphan γ m fm true W Hm) as W1.
      assert (H1n : fibers (set_fiber Σ γ m (orphan fm)) n = Some f).
      { cbn; unfold fupd; rewrite (proj2 (Nat.eqb_neq n m) Hnm); exact Hn. }
      apply (wf_regroup _ n f f' W1 H1n).
      - unfold fprovs; cbn; rewrite Hc, (G_provs l' Hk'), (G_provs l Hk); reflexivity.
      - unfold fdeps; cbn; rewrite Hc, (G_deps l' Hk'), (G_deps l Hk); reflexivity.
      - left; reflexivity.
      - rewrite Hl; reflexivity.
      - rewrite Hl; reflexivity.
      - intros y Hy; rewrite Hl; cbn in Hy |- *; apply in_uspawns; apply in_uspawns, Kms in Hy; exact (proj1 Hy).
      - intros x fx Hx Hp; cbn in Hx; unfold fupd in Hx.
        destruct (Nat.eqb_spec x m) as [->|Hxm]; [injection Hx as <-; discriminate|].
        destruct (wf_parent _ _ _ _ W x fx n Hx Hp) as (fq & Hq & _ & Hs).
        rewrite Hn in Hq; injection Hq as <-; rewrite Hl in Hs; cbn in Hs |- *.
        apply in_uspawns, Kms; split; [apply in_uspawns; exact Hs | exact Hxm].
      - intros k p; rewrite Hl; cbn; split; intros H; [exfalso; exact (uprov_spawns _ _ _ H) | exfalso; exact (uprov_spawns _ _ _ H)].
      - intros _; apply upu_spawns. }
    (* items: the group holds none, the others keep theirs *)
    assert (FRx : FR Σ γ γ').
    { intros x fx Hx; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
      + left; unfold uacc; cbn; apply uops_spawns.
      + right; exists fm, []; auto.
      + right; exists fx, []; auto. }
    assert (FRBx : FRB Σ γ γ').
    { intros x fx Hx.
      destruct (Nat.eq_dec x n) as [->|Hxn].
      { left; rewrite Hn in Hx; injection Hx as <-; unfold uacc; rewrite Hl; apply uops_spawns. }
      destruct (Nat.eq_dec x m) as [->|Hxm].
      { right; exists (orphan fm); rewrite Hm in Hx; injection Hx as <-; auto. }
      right; exists fx; split; [exact (Lo x fx Hx Hxn Hxm) | reflexivity]. }
    (* what a parent sees: the group with its old component *)
    set (δ := setc γ' n f' (G l)).
    assert (Ld : forall y, fibers δ y =
              if Nat.eqb y n then Some (mkFiber Σ (G l) (parent f) (disposed f) (Active Σ (map USpawn ms') w))
              else fibers γ' y) by (intros; reflexivity).
    assert (Nd : forall y fy', fibers δ y = Some fy' -> exists fy, fibers γ y = Some fy /\ fcomp fy = fcomp fy').
    { intros y fy' Hy; rewrite Ld in Hy; destruct (Nat.eqb_spec y n) as [->|Hyn].
      - injection Hy as <-; exists f; split; [exact Hn | exact Hc].
      - destruct (Lc y fy' Hy) as [[E _]|[[-> ->]|(_ & _ & H)]]; [contradiction | exists fm; auto | exists fy'; auto]. }
    split.
    { split.
      - exact W'.
      - (* Prov *)
        destruct (t_prov _ _ _ _ _ TI) as [PV1 PV2]; split.
        + intros x fx Hx; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
          * split; [intros P0 a0 w0 E; discriminate | intros k p t g Hin; exfalso; exact (uop_spawns _ _ _ _ _ Hin)].
          * exact (PV1 m fm Hm).
          * exact (PV1 x fx H).
        + assert (Ub : forall x fx k p t g, fibers γ' x = Some fx -> In (UOp Σ k p t g) (acc_of (life fx)) ->
                    exists fx0, fibers γ x = Some fx0 /\ In (UOp Σ k p t g) (acc_of (life fx0))).
          { intros x fx k p t g Hx Hin; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
            - exfalso; exact (uop_spawns _ _ _ _ _ Hin).
            - exists fm; auto.
            - exists fx; auto. }
          intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
          destruct (Ub _ _ _ _ _ _ H1 I1) as (g1' & G1 & J1); destruct (Ub _ _ _ _ _ _ H2 I2) as (g2' & G2 & J2).
          exact (PV2 m1 m2 g1' g2' k1 p1 g1 k2 p2 g2 t Hne G1 G2 J1 J2).
      - exact (i2_pid _ _ _ (t_inv2 _ _ _ _ _ TI)).
      - (* SpawnProv, with the hole at the group *)
        destruct (t_inv2 _ _ _ _ _ TI) as [PU SP].
        intros x fx y fy Hx Hin Hy.
        destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(Hxn & Hxm & H)]].
        + cbn in Hin; apply in_uspawns in Hin.
          rewrite (proj2 (Nat.eqb_neq y n) (Mne y (proj1 (proj1 (Kms y) Hin)))).
          rewrite (Mem y Hin) in Hy.
          destruct (f2_in_r _ _ _ y F' Hin) as (cy & Hcy & Ecy); rewrite (Ecy fy Hy).
          apply member_spawns; [exact Hk' | apply in_rev; exact Hcy].
        + cbn in Hin; destruct (Nat.eqb_spec y n) as [->|Hyn].
          * rewrite <- Hc; exact (SP m fm n f Hm Hin Hn).
          * destruct (Cb y fy Hy Hyn) as (fy0 & Hy0 & Ec); rewrite <- Ec; exact (SP m fm y fy0 Hm Hin Hy0).
        + destruct (Nat.eqb_spec y n) as [->|Hyn].
          * rewrite <- Hc; exact (SP x fx n f H Hin Hn).
          * destruct (Cb y fy Hy Hyn) as (fy0 & Hy0 & Ec); rewrite <- Ec; exact (SP x fx y fy0 H Hin Hy0).
      - (* LoadBound *)
        intros x fx P0 a0 w0 Hx Hl0; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
        + discriminate.
        + exact (t_lb _ _ _ _ _ TI m fm P0 a0 w0 Hm Hl0).
        + exact (t_lb _ _ _ _ _ TI x fx P0 a0 w0 H Hl0).
      - (* SpawnOwn *)
        pose proof (t_so _ _ _ _ _ TI) as SO.
        intros x fx y fy Hx Hin Hy.
        destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(Hxn & Hxm & H)]].
        + cbn in Hin; apply in_uspawns in Hin; pose proof (proj2 (proj1 (Kms y) Hin)) as Hym.
          rewrite (Mem y Hin) in Hy; rewrite (SO n f y fy Hn ltac:(rewrite Hl; apply in_uspawns, Kms; exact Hin) Hy).
          reflexivity.
        + cbn in Hin.
          assert (Hym : y <> m).
          { intros ->; pose proof (child_ne γ m fm m fm SI SL Hm Hin Hm); lia. }
          destruct (Pb y fy Hy Hym) as (fy0 & Hy0 & Ep); rewrite <- Ep; exact (SO m fm y fy0 Hm Hin Hy0).
        + assert (Hym : y <> m).
          { intros ->; rewrite (SO x fx m fm H Hin Hm) in Pm; injection Pm; auto. }
          destruct (Pb y fy Hy Hym) as (fy0 & Hy0 & Ep); rewrite <- Ep; exact (SO x fx y fy0 H Hin Hy0).
      - (* ProvideInv *)
        pose proof (c0_pi _ _ _ _ _ (s_c _ _ _ _ _ SI)) as PI.
        intros x fx Hx; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
        + unfold PIF; cbn; intros k Hk0; rewrite (G_provs l' Hk') in Hk0.
          pose proof (PI n f Hn) as Pf; unfold PIF in Pf; rewrite Hl, Hc, (G_provs l Hk) in Pf.
          destruct (Pf k Hk0) as (p & Hp); exfalso; exact (uprov_spawns _ _ _ Hp).
        + exact (PI m fm Hm).
        + exact (PI x fx H).
      - exact (gf_frame _ _ _ _ γ γ' SI FRx (fun t _ => eq_refl)).
      - apply (inv_frame _ _ _ _ γ γ' SI (fun k b Hb => Hb) (fun p _ => eq_refl) (fun t _ => eq_refl)).
        intros k b t _; split; [apply item_back; exact FRx | apply item_fwd; exact FRBx].
      - (* EPInv, with the hole at the group *)
        intros fx' Hfx'; rewrite Ln in Hfx'; injection Hfx' as <-; fold δ.
        intros x fx Hx; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(Hxn & Hxm & H)]].
        + unfold epl; cbn [life fcomp f']; exists (map TSpawn (rev l')); split.
          * apply (tr_g (G l') l' _ l' []); [exact (G_body l' Hk') | rewrite app_nil_r; reflexivity].
          * apply corr_sp; apply (f2_mono (CompAt γ)); [|exact F'].
            intros y cy Hy Hc0 fy Hfy; rewrite Ld in Hfy.
            rewrite (proj2 (Nat.eqb_neq y n) (Mne y (proj1 (proj1 (Kms y) Hy)))), (Mem y Hy) in Hfy; exact (Hc0 fy Hfy).
        + exact (ep_frame γ δ m fm SI EP Hm eq_refl eq_refl (fun y fy' Hy _ => Nd y fy' Hy)).
        + exact (ep_frame γ δ x fx SI EP H eq_refl eq_refl (fun y fy' Hy _ => Nd y fy' Hy)). }
    - (* SLInv *)
      assert (Lf : forall y, Live Σ γ y -> y <> m -> Live Σ γ' y).
      { intros y (fy & Hy & Hd) Hym; destruct (Nat.eq_dec y n) as [->|Hyn].
        - rewrite Hn in Hy; injection Hy as <-; exists f'; split; [exact Ln | exact Hd].
        - exists fy; split; [exact (Lo y fy Hy Hyn Hym) | exact Hd]. }
      split.
      + intros x fx y Hx Hin; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(Hxn & Hxm & H)]].
        * cbn in Hin; rewrite spawns_map in Hin; right.
          pose proof (proj1 (Kms y) Hin) as [Hy Hym].
          assert (Hy' : In y (spawns (acc_of (life f)))) by (rewrite Hl; cbn; rewrite spawns_map; exact Hy).
          apply Lf; [|exact Hym].
          apply (live_kept Σ γ n f y SL Hn Hy'); rewrite Hl; intros (a1 & w1 & z1 & E); discriminate.
        * cbn in Hin |- *; destruct (sl_live _ _ SL m fm y Hm Hin) as [Hh|Hv]; [left; exact Hh | right].
          apply Lf; [exact Hv|]; intros ->.
          destruct Hv as (fy & Hy & _); apply in_spawns in Hin.
          pose proof (child_ne γ m fm m fy SI SL Hm Hin Hy); lia.
        * destruct (sl_live _ _ SL x fx y H Hin) as [Hh|Hv]; [left; exact Hh | right].
          apply Lf; [exact Hv|]; intros ->; apply in_spawns in Hin.
          rewrite (child_parent γ x fx m fm SI H Hin Hm) in Pm; injection Pm; auto.
      + intros x fx Hx; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
        * cbn; rewrite spawns_map; unfold ms'; apply NoDup_rev, remn_nodup, NoDup_rev; exact ND.
        * exact (sl_nodup _ _ SL m fm Hm).
        * exact (sl_nodup _ _ SL x fx H).
      + intros x fx q Hx Hq; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
        * exact (sl_par _ _ SL n f q Hn Hq).
        * discriminate.
        * exact (sl_par _ _ SL x fx q H Hq).
  Qed.

  (** ** Adopting a new member *)
  Definition adopt_st (γ : State) n (f : Fiber) c l' (acc : list Undo) (w : @View K) : State :=
    set_fiber Σ (set_life Σ (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ)
        (Some (mkFiber Σ c (Some n) false (Inactive Σ None)))))) n f (Active Σ (USpawn (next γ) :: acc) w)) n
      (mkFiber Σ (G l') (parent f) (disposed f) (Active Σ (USpawn (next γ) :: acc) w)).

  (** [Adopt γ n l c γ']: the group [n], Active as [G l] and not retired,
      spawns a new member [c] on top, as [O-React] does. *)
  Inductive Adopt (γ : State) (n : nat) (l : list C) (c : C) : State -> Prop :=
  | ad_intro f acc w :
      fibers γ n = Some f -> life f = Active Σ acc w -> disposed f = false -> fcomp f = G l ->
      Adm l -> Adm (l ++ [c]) -> conflict K_eq_dec Σ prog γ c = false ->
      Adopt γ n l c (adopt_st γ n f c (l ++ [c]) acc w).

  Theorem adopt_invH (γ γ' : State) n l c :
    PInv γ -> SLInv γ -> Adopt γ n l c γ' -> PInvH γ' n (G l) /\ SLInv γ'.
  Proof.
    intros P SL D; destruct D as [f acc w Hn Hl Hd Hc Hk Hk' Hcf].
    pose proof (p_s _ _ _ _ _ P) as SI; pose proof (p_e _ _ _ _ _ P) as EP.
    pose proof (sinv_wf _ _ _ _ _ SI) as W.
    pose proof (c0_t _ _ _ _ _ (s_c _ _ _ _ _ SI)) as TI.
    destruct (grp_acc γ n f acc w l P Hn Hl Hc Hk) as (ms & -> & F).
    set (l' := l ++ [c]) in *.
    set (N := next γ).
    set (child := (mkFiber Σ c (Some n) false (Inactive Σ None) : Fiber)).
    set (f' := mkFiber Σ (G l') (parent f) (disposed f) (Active Σ (USpawn N :: map USpawn ms) w)).
    set (γ' := adopt_st γ n f c l' (map USpawn ms) w).
    assert (HnN : n < N) by exact (wf_names _ _ _ _ W n f Hn).
    assert (Lk : forall x, fibers γ' x = if Nat.eqb x n then Some f' else if Nat.eqb x N then Some child else fibers γ x).
    { intros x; unfold γ', adopt_st; cbn; unfold fupd; destruct (Nat.eqb x n); reflexivity. }
    assert (Lc : forall x fx, fibers γ' x = Some fx ->
              (x = n /\ fx = f') \/ (x = N /\ fx = child) \/ (x <> n /\ x <> N /\ fibers γ x = Some fx)).
    { intros x fx H; rewrite Lk in H; destruct (Nat.eqb_spec x n) as [->|Hxn]; [injection H as <-; auto|].
      destruct (Nat.eqb_spec x N) as [->|HxN]; [injection H as <-; auto | right; right; auto]. }
    assert (Old : forall x fx, fibers γ x = Some fx -> x < N) by (intros x fx H; exact (wf_names _ _ _ _ W x fx H)).
    assert (Lo : forall x fx, fibers γ x = Some fx -> x <> n -> fibers γ' x = Some fx).
    { intros x fx H Hxn; pose proof (Old x fx H).
      rewrite Lk, (proj2 (Nat.eqb_neq x n) Hxn), (proj2 (Nat.eqb_neq x N) ltac:(lia)); exact H. }
    assert (Ln : fibers γ' n = Some f') by (rewrite Lk, Nat.eqb_refl; reflexivity).
    assert (LN : fibers γ' N = Some child) by (rewrite Lk, (proj2 (Nat.eqb_neq N n) ltac:(lia)), Nat.eqb_refl; reflexivity).
    assert (Mlt : forall y, In y ms -> y < N).
    { intros y Hy; apply (wf_spawn_lt _ _ _ _ W n f y Hn); rewrite Hl; apply in_uspawns; exact Hy. }
    assert (Mne : forall y, In y ms -> y <> n).
    { intros y Hy E; subst y.
      assert (Hin : In (USpawn n) (acc_of (life f))) by (rewrite Hl; apply in_uspawns; exact Hy).
      pose proof (child_ne γ n f n f SI SL Hn Hin Hn); lia. }
    assert (Mem : forall y, In y ms -> fibers γ' y = fibers γ y).
    { intros y Hy; pose proof (Mlt y Hy).
      rewrite Lk, (proj2 (Nat.eqb_neq y n) (Mne y Hy)), (proj2 (Nat.eqb_neq y N) ltac:(lia)); reflexivity. }
    assert (F' : Forall2 (CompAt γ') (N :: ms) (rev l')).
    { unfold l'; rewrite rev_app_distr; cbn [rev app]; constructor.
      - intros fy Hy; rewrite LN in Hy; injection Hy as <-; reflexivity.
      - apply (f2_mono (CompAt γ)); [|exact F]; intros y cy Hy Hc0 fy Hfy; rewrite (Mem y Hy) in Hfy; exact (Hc0 fy Hfy). }
    assert (Cb : forall y fy', fibers γ' y = Some fy' -> y <> n -> y < N -> exists fy, fibers γ y = Some fy /\ fcomp fy = fcomp fy').
    { intros y fy' Hy Hne Hlt; destruct (Lc y fy' Hy) as [[-> _]|[[-> _]|(_ & _ & H)]]; [contradiction | lia | exists fy'; auto]. }
    (* WF *)
    assert (W' : WF γ').
    { set (fX := mkFiber Σ (fcomp f) (parent f) (disposed f) (Active Σ (USpawn N :: map USpawn ms) w)).
      pose proof (wf_spawn_at _ _ _ γ n f c (Active Σ (USpawn N :: map USpawn ms) w) W Hn
                    ltac:(rewrite Hl; reflexivity) ltac:(rewrite Hl; reflexivity) ltac:(rewrite Hl; reflexivity)
                    eq_refl Hcf) as W1.
      set (X := set_life Σ (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) N (Some child)))) n f
                  (Active Σ (USpawn N :: map USpawn ms) w)) in W1.
      assert (HX : fibers X n = Some fX) by (cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity).
      apply (wf_regroup X n fX f' W1 HX).
      - unfold fprovs; cbn; rewrite Hc, (G_provs l' Hk'), (G_provs l Hk); reflexivity.
      - unfold fdeps; cbn; rewrite Hc, (G_deps l' Hk'), (G_deps l Hk); reflexivity.
      - left; reflexivity.
      - reflexivity.
      - reflexivity.
      - intros y Hy; exact Hy.
      - intros x fx Hx Hp; destruct (wf_parent _ _ _ _ W1 x fx n Hx Hp) as (fq & Hq & _ & Hs).
        change (fibers X n = Some fq) in Hq; rewrite HX in Hq; injection Hq as <-; exact Hs.
      - intros k p; reflexivity.
      - intros U; exact U. }
    assert (FRx : FR Σ γ γ').
    { intros x fx Hx; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
      + left; unfold uacc; cbn; apply uops_spawns.
      + left; reflexivity.
      + right; exists fx, []; auto. }
    assert (FRBx : FRB Σ γ γ').
    { intros x fx Hx.
      destruct (Nat.eq_dec x n) as [->|Hxn].
      { left; rewrite Hn in Hx; injection Hx as <-; unfold uacc; rewrite Hl; apply uops_spawns. }
      right; exists fx; split; [exact (Lo x fx Hx Hxn) | reflexivity]. }
    set (δ := setc γ' n f' (G l)).
    assert (Ld : forall y, fibers δ y =
              if Nat.eqb y n then Some (mkFiber Σ (G l) (parent f) (disposed f) (Active Σ (USpawn N :: map USpawn ms) w))
              else fibers γ' y) by (intros; reflexivity).
    assert (Nd : forall y fy', fibers δ y = Some fy' -> y < N -> exists fy, fibers γ y = Some fy /\ fcomp fy = fcomp fy').
    { intros y fy' Hy Hlt; rewrite Ld in Hy; destruct (Nat.eqb_spec y n) as [->|Hyn].
      - injection Hy as <-; exists f; split; [exact Hn | exact Hc].
      - destruct (Lc y fy' Hy) as [[E _]|[[-> _]|(_ & _ & H)]]; [contradiction | lia | exists fy'; auto]. }
    split.
    { split.
      - exact W'.
      - destruct (t_prov _ _ _ _ _ TI) as [PV1 PV2]; split.
        + intros x fx Hx; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
          * split; [intros P0 a0 w0 E; discriminate|].
            intros k p t g [E|Hin]; [discriminate | exfalso; exact (uop_spawns _ _ _ _ _ Hin)].
          * apply ProvF_inactive with (z := None); reflexivity.
          * apply (ProvF_mono _ _ (next γ)); [cbn; lia | exact (PV1 x fx H)].
        + assert (Ub : forall x fx k p t g, fibers γ' x = Some fx -> In (UOp Σ k p t g) (acc_of (life fx)) ->
                    exists fx0, fibers γ x = Some fx0 /\ In (UOp Σ k p t g) (acc_of (life fx0))).
          { intros x fx k p t g Hx Hin; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
            - destruct Hin as [E|Hin]; [discriminate | exfalso; exact (uop_spawns _ _ _ _ _ Hin)].
            - destruct Hin.
            - exists fx; auto. }
          intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
          destruct (Ub _ _ _ _ _ _ H1 I1) as (g1' & G1 & J1); destruct (Ub _ _ _ _ _ _ H2 I2) as (g2' & G2 & J2).
          exact (PV2 m1 m2 g1' g2' k1 p1 g1 k2 p2 g2 t Hne G1 G2 J1 J2).
      - exact (i2_pid _ _ _ (t_inv2 _ _ _ _ _ TI)).
      - destruct (t_inv2 _ _ _ _ _ TI) as [PU SP].
        intros x fx y fy Hx Hin Hy.
        destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(Hxn & HxN & H)]].
        + change (In (USpawn y) (map USpawn (N :: ms))) in Hin; apply in_uspawns in Hin.
          assert (Hyn : y <> n) by (destruct Hin as [<-|Hin]; [lia | exact (Mne y Hin)]).
          rewrite (proj2 (Nat.eqb_neq y n) Hyn).
          destruct (f2_in_r _ _ _ y F' Hin) as (cy & Hcy & Ecy); rewrite (Ecy fy Hy).
          apply member_spawns; [exact Hk' | apply in_rev; exact Hcy].
        + destruct Hin.
        + pose proof (wf_spawn_lt _ _ _ _ W x fx y H Hin) as Hlt.
          destruct (Nat.eqb_spec y n) as [->|Hyn].
          { rewrite <- Hc; exact (SP x fx n f H Hin Hn). }
          destruct (Cb y fy Hy Hyn Hlt) as (fy0 & Hy0 & Ec); rewrite <- Ec; exact (SP x fx y fy0 H Hin Hy0).
      - intros x fx P0 a0 w0 Hx Hl0; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]];
          [discriminate | discriminate | exact (t_lb _ _ _ _ _ TI x fx P0 a0 w0 H Hl0)].
      - pose proof (t_so _ _ _ _ _ TI) as SO.
        intros x fx y fy Hx Hin Hy.
        destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(Hxn & HxN & H)]].
        + destruct Hin as [E|Hin].
          * injection E as <-; rewrite LN in Hy; injection Hy as <-; reflexivity.
          * apply in_uspawns in Hin; rewrite (Mem y Hin) in Hy.
            exact (SO n f y fy Hn ltac:(rewrite Hl; apply in_uspawns; exact Hin) Hy).
        + destruct Hin.
        + pose proof (wf_spawn_lt _ _ _ _ W x fx y H Hin) as Hlt.
          destruct (Nat.eq_dec y n) as [->|Hyn].
          { rewrite Ln in Hy; injection Hy as <-; exact (SO x fx n f H Hin Hn). }
          destruct (Lc y fy Hy) as [[E _]|[[E _]|(_ & _ & H0)]]; [contradiction | lia | exact (SO x fx y fy H Hin H0)].
      - pose proof (c0_pi _ _ _ _ _ (s_c _ _ _ _ _ SI)) as PI.
        intros x fx Hx; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
        + unfold PIF; cbn; intros k Hk0; rewrite (G_provs l' Hk') in Hk0.
          pose proof (PI n f Hn) as Pf; unfold PIF in Pf; rewrite Hl, Hc, (G_provs l Hk) in Pf.
          destruct (Pf k Hk0) as (p & Hp); exfalso; exact (uprov_spawns _ _ _ Hp).
        + exact Logic.I.
        + exact (PI x fx H).
      - exact (gf_frame _ _ _ _ γ γ' SI FRx (fun t _ => eq_refl)).
      - apply (inv_frame _ _ _ _ γ γ' SI (fun k b Hb => Hb) (fun p _ => eq_refl) (fun t _ => eq_refl)).
        intros k b t _; split; [apply item_back; exact FRx | apply item_fwd; exact FRBx].
      - intros fx' Hfx'; rewrite Ln in Hfx'; injection Hfx' as <-; fold δ.
        intros x fx Hx; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(Hxn & HxN & H)]].
        + unfold epl; cbn [life fcomp f']; exists (map TSpawn (rev l')); split.
          * apply (tr_g (G l') l' _ l' []); [exact (G_body l' Hk') | rewrite app_nil_r; reflexivity].
          * apply (corr_sp δ _ w (N :: ms) _); apply (f2_mono (CompAt γ')); [|exact F'].
            intros y cy Hy Hc0 fy Hfy; rewrite Ld in Hfy.
            assert (Hyn : y <> n) by (destruct Hy as [<-|Hy]; [lia | exact (Mne y Hy)]).
            rewrite (proj2 (Nat.eqb_neq y n) Hyn) in Hfy; exact (Hc0 fy Hfy).
        + exact Logic.I.
        + exact (ep_frame γ δ x fx SI EP H eq_refl eq_refl Nd). }
    - assert (Lf : forall y, Live Σ γ y -> Live Σ γ' y).
      { intros y (fy & Hy & Hdy); destruct (Nat.eq_dec y n) as [->|Hyn].
        - rewrite Hn in Hy; injection Hy as <-; exists f'; split; [exact Ln | exact Hdy].
        - exists fy; split; [exact (Lo y fy Hy Hyn) | exact Hdy]. }
      split.
      + intros x fx y Hx Hin; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(Hxn & HxN & H)]].
        * cbn in Hin; rewrite spawns_map in Hin; right; destruct Hin as [<-|Hy].
          -- exists child; split; [exact LN | reflexivity].
          -- apply Lf.
             assert (Hy' : In y (spawns (acc_of (life f)))) by (rewrite Hl; cbn; rewrite spawns_map; exact Hy).
             apply (live_kept Σ γ n f y SL Hn Hy'); rewrite Hl; intros (a1 & w1 & z1 & E); discriminate.
        * destruct Hin.
        * destruct (sl_live _ _ SL x fx y H Hin) as [Hh|Hv]; [left; exact Hh | right; exact (Lf y Hv)].
      + intros x fx Hx; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
        * cbn; rewrite spawns_map; constructor; [intros Hin; pose proof (Mlt N Hin); lia|].
          pose proof (sl_nodup _ _ SL n f Hn) as Ndp; rewrite Hl in Ndp; cbn in Ndp; rewrite spawns_map in Ndp; exact Ndp.
        * constructor.
        * exact (sl_nodup _ _ SL x fx H).
      + intros x fx q Hx Hq; destruct (Lc x fx Hx) as [[-> ->]|[[-> ->]|(_ & _ & H)]].
        * exact (sl_par _ _ SL n f q Hn Hq).
        * cbn in Hq; injection Hq as <-; exact HnN.
        * exact (sl_par _ _ SL x fx q H Hq).
  Qed.

  (** ** Retagging a parent group *)
  Lemma f2_len {A B} (R : A -> B -> Prop) l1 l2 i u :
    Forall2 R l1 l2 -> nth_error l1 i = Some u -> exists v, nth_error l2 i = Some v.
  Proof.
    intros H; revert i; induction H as [|x y l1 l2 Rxy H IH]; intros [|i] E; cbn in E |- *; try discriminate; eauto.
  Qed.

  Lemma f2_upd {A B} (R R' : A -> B -> Prop) l1 l2 k a b :
    Forall2 R l1 l2 -> nth_error l1 k = Some a -> R' a b ->
    (forall i u v, i <> k -> nth_error l1 i = Some u -> nth_error l2 i = Some v -> R u v -> R' u v) ->
    Forall2 R' l1 (upd_nth k b l2).
  Proof.
    intros H; revert k; induction H as [|x y l1 l2 Rxy H IH]; intros k E Rab Ho; [destruct k; discriminate|].
    destruct k as [|k]; cbn in E |- *.
    - injection E as ->; constructor; [exact Rab|].
      clear IH; assert (G2 : forall i u v, nth_error l1 i = Some u -> nth_error l2 i = Some v -> R u v -> R' u v)
        by (intros i u v Hu Hv Ruv; exact (Ho (Datatypes.S i) u v ltac:(discriminate) Hu Hv Ruv)).
      clear Ho; induction H as [|x' y' l1 l2 Rx H IH]; constructor.
      + exact (G2 0 x' y' eq_refl eq_refl Rx).
      + apply IH; intros i u v; exact (G2 (Datatypes.S i) u v).
    - constructor; [exact (Ho 0 x y ltac:(discriminate) eq_refl eq_refl Rxy)|].
      apply (IH k E Rab); intros i u v Hi; exact (Ho (Datatypes.S i) u v ltac:(congruence)).
  Qed.

  (** The parent [p] of a group [x] whose component changed: switching
      [p] to the list with [x]'s new component at [x]'s position moves the
      hole from [x] to [p]. *)
  Theorem retag_inv (γ : State) x c fx p fp acc w lp k :
    PInvH γ x c -> SLInv γ -> fibers γ x = Some fx -> parent fx = Some p -> fibers γ p = Some fp ->
    life fp = Active Σ acc w -> fcomp fp = G lp -> Adm lp -> Adm (upd_nth k (fcomp fx) lp) -> nth_error (rev acc) k = Some (USpawn x) ->
    PInvH (setc γ p fp (G (upd_nth k (fcomp fx) lp))) p (G lp) /\ SLInv (setc γ p fp (G (upd_nth k (fcomp fx) lp))).
  Proof.
    intros H SL Hx Px Hp Hl Hc Hk Hk2 Hj.
    pose proof (h_wf _ _ _ H) as W.
    set (lp' := upd_nth k (fcomp fx) lp).
    assert (Hk' : Adm lp') by exact Hk2.
    set (fp' := mkFiber Σ (G lp') (parent fp) (disposed fp) (life fp)).
    set (γ' := setc γ p fp (G lp')).
    assert (Lk : forall y, fibers γ' y = if Nat.eqb y p then Some fp' else fibers γ y) by (intros; reflexivity).
    assert (Hpx : p < x) by exact (sl_par _ _ SL x fx p Hx Px).
    assert (Lx : fibers γ' x = Some fx) by (rewrite Lk, (proj2 (Nat.eqb_neq x p) ltac:(lia)); exact Hx).
    assert (Lp : fibers γ' p = Some fp') by (rewrite Lk, Nat.eqb_refl; reflexivity).
    assert (Lc : forall y fy, fibers γ' y = Some fy -> (y = p /\ fy = fp') \/ (y <> p /\ fibers γ y = Some fy)).
    { intros y fy Hy; rewrite Lk in Hy; destruct (Nat.eqb_spec y p) as [->|Hyp]; [injection Hy as <-; auto | auto]. }
    assert (Lo : forall y fy, fibers γ y = Some fy -> y <> p -> fibers γ' y = Some fy).
    { intros y fy Hy Hyp; rewrite Lk, (proj2 (Nat.eqb_neq y p) Hyp); exact Hy. }
    (* only the component of [p] changed *)
    assert (Bk : forall y fy, fibers γ' y = Some fy -> exists fy0, fibers γ y = Some fy0 /\
              parent fy = parent fy0 /\ life fy = life fy0 /\ disposed fy = disposed fy0).
    { intros y fy Hy; destruct (Lc y fy Hy) as [[-> ->]|[_ H0]]; [exists fp; auto | exists fy; auto]. }
    (* the parent's members, read in the hole state *)
    set (δ0 := setc γ x fx c).
    pose proof (h_ep _ _ _ H fx Hx p fp Hp) as Ep; rewrite Hl, Hc in Ep.
    destruct (grp_acc_epl δ0 (G lp) acc w lp Ep (G_body lp Hk)) as (ms & -> & F).
    assert (Hjx : nth_error (rev ms) k = Some x).
    { rewrite <- map_rev in Hj; exact (nth_map_inv USpawn ltac:(intros a b E; injection E; auto) _ _ _ Hj). }
    assert (ND : NoDup ms).
    { pose proof (sl_nodup _ _ SL p fp Hp) as N; rewrite Hl in N; cbn [acc_of] in N; rewrite spawns_map in N; exact N. }
    assert (Mpr : forall y, In y ms -> exists fy, fibers γ y = Some fy /\ parent fy = Some p /\ p < y).
    { intros y Hy.
      assert (Hy' : In y (spawns (acc_of (life fp)))) by (rewrite Hl; cbn; rewrite spawns_map; exact Hy).
      destruct (live_kept Σ γ p fp y SL Hp Hy' ltac:(rewrite Hl; intros (a1 & w1 & z1 & E); discriminate)) as (fy & Hfy & _).
      assert (Py : parent fy = Some p).
      { apply (h_so _ _ _ H p fp y fy Hp); [rewrite Hl; apply in_uspawns; exact Hy | exact Hfy]. }
      exists fy; split; [exact Hfy|]; split; [exact Py | exact (sl_par _ _ SL y fy p Hfy Py)]. }
    assert (Mne : forall y, In y ms -> y <> p) by (intros y Hy; destruct (Mpr y Hy) as (_ & _ & _ & L); lia).
    assert (Fms : Forall2 (CompAt γ') ms (rev lp')).
    { assert (F2 : Forall2 (CompAt δ0) (rev ms) lp) by (pose proof (f2_rev' _ _ _ F) as F2; rewrite rev_involutive in F2; exact F2).
      assert (F4 : Forall2 (CompAt γ') (rev ms) lp').
      { apply (f2_upd (CompAt δ0) (CompAt γ') (rev ms) lp k x (fcomp fx) F2 Hjx).
        - intros fy Hy; rewrite Lx in Hy; injection Hy as <-; reflexivity.
        - intros i u v Hik Hu Hv Huv fu Hfu.
          assert (Hux : u <> x).
          { intros ->; apply Hik; apply (proj1 (NoDup_nth_error (rev ms)) (NoDup_rev ND) i k);
              [apply nth_error_Some; congruence | congruence]. }
          assert (Hup : u <> p) by (apply Mne, in_rev; exact (nth_error_In _ _ Hu)).
          apply Huv; rewrite Lk, (proj2 (Nat.eqb_neq u p) Hup) in Hfu.
          cbn; unfold fupd; rewrite (proj2 (Nat.eqb_neq u x) Hux); exact Hfu. }
      pose proof (f2_rev' _ _ _ F4) as F5; rewrite rev_involutive in F5; exact F5. }
    set (δ := setc γ' p fp' (G lp)).
    assert (Ld : forall y, fibers δ y = if Nat.eqb y p then Some (mkFiber Σ (G lp) (parent fp) (disposed fp) (life fp))
                                        else fibers γ' y) by (intros; reflexivity).
    assert (Item' : forall k0 q t, Item Σ γ' k0 q t <-> Item Σ γ k0 q t).
    { intros k0 q t; split.
      - intros (y & fy & g & Hy & I); destruct (Lc y fy Hy) as [[-> ->]|[_ H0]]; [|exists y, fy, g; auto].
        unfold uacc in I; cbn in I; rewrite Hl in I; cbn in I; rewrite uops_spawns in I; destruct I.
      - intros (y & fy & g & Hy & I); destruct (Nat.eq_dec y p) as [->|Hyp].
        + rewrite Hp in Hy; injection Hy as <-; unfold uacc in I; rewrite Hl in I; cbn in I; rewrite uops_spawns in I; destruct I.
        + exists y, fy, g; split; [exact (Lo y fy Hy Hyp) | exact I]. }
    split; [split|].
    - (* WF *)
      apply (wf_regroup γ p fp fp' W Hp).
      + unfold fprovs; cbn; rewrite Hc, (G_provs lp' Hk'), (G_provs lp Hk); reflexivity.
      + unfold fdeps; cbn; rewrite Hc, (G_deps lp' Hk'), (G_deps lp Hk); reflexivity.
      + left; reflexivity.
      + reflexivity.
      + reflexivity.
      + intros y Hy; exact Hy.
      + intros y fy Hy Py; destruct (wf_parent _ _ _ _ W y fy p Hy Py) as (fq & Hq & _ & Hs).
        rewrite Hp in Hq; injection Hq as <-; exact Hs.
      + intros; reflexivity.
      + intros U; exact U.
    - (* Prov *)
      destruct (h_prov _ _ _ H) as [PV1 PV2]; split.
      + intros y fy Hy; destruct (Lc y fy Hy) as [[-> ->]|[_ H0]]; [|exact (PV1 y fy H0)].
        split; cbn; rewrite Hl; [intros P0 a0 w0 E; discriminate | intros k0 q t g Hin; exfalso; exact (uop_spawns _ _ _ _ _ Hin)].
      + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
        destruct (Bk _ _ H1) as (g1' & G1 & _ & E1 & _); destruct (Bk _ _ H2) as (g2' & G2 & _ & E2 & _).
        rewrite E1 in I1; rewrite E2 in I2; exact (PV2 m1 m2 g1' g2' k1 p1 g1 k2 p2 g2 t Hne G1 G2 I1 I2).
    - exact (h_pu _ _ _ H).
    - (* SpawnProv, the hole now at [p] *)
      intros y fy m fm Hy Hin Hm.
      destruct (Lc y fy Hy) as [[-> ->]|[Hyp H0]].
      + cbn in Hin; rewrite Hl in Hin; cbn in Hin; apply in_uspawns in Hin.
        rewrite (proj2 (Nat.eqb_neq m p) (Mne m Hin)).
        destruct (f2_in_r _ _ _ m Fms Hin) as (cm & Hcm & Ecm); rewrite (Ecm fm Hm).
        apply member_spawns; [exact Hk' | apply in_rev; exact Hcm].
      + pose proof (h_sp _ _ _ H y fy) as S0.
        destruct (Nat.eqb_spec m p) as [->|Hmp].
        * pose proof (S0 p fp H0 Hin Hp) as S1; rewrite (proj2 (Nat.eqb_neq p x) ltac:(lia)), Hc in S1; exact S1.
        * rewrite Lk, (proj2 (Nat.eqb_neq m p) Hmp) in Hm.
          destruct (Nat.eqb_spec m x) as [->|Hmx].
          -- exfalso; rewrite Hx in Hm; injection Hm as <-.
             rewrite (h_so _ _ _ H y fy x fx H0 Hin Hx) in Px; injection Px; auto.
          -- pose proof (S0 m fm H0 Hin Hm) as S1; rewrite (proj2 (Nat.eqb_neq m x) Hmx) in S1; exact S1.
    - intros y fy P0 a0 w0 Hy Hl0; destruct (Lc y fy Hy) as [[-> ->]|[_ H0]].
      + cbn in Hl0; rewrite Hl in Hl0; discriminate.
      + exact (h_lb _ _ _ H y fy P0 a0 w0 H0 Hl0).
    - intros y fy m fm Hy Hin Hm.
      destruct (Bk _ _ Hy) as (fy0 & Hy0 & _ & Ey & _); destruct (Bk _ _ Hm) as (fm0 & Hm0 & Em & _).
      rewrite Em; rewrite Ey in Hin; exact (h_so _ _ _ H y fy0 m fm0 Hy0 Hin Hm0).
    - intros y fy Hy; destruct (Lc y fy Hy) as [[-> ->]|[_ H0]]; [|exact (h_pi _ _ _ H y fy H0)].
      unfold PIF; cbn; rewrite Hl; intros k0 Hk0; rewrite (G_provs lp' Hk') in Hk0.
      pose proof (h_pi _ _ _ H p fp Hp) as Pf; unfold PIF in Pf; rewrite Hl, Hc, (G_provs lp Hk) in Pf.
      destruct (Pf k0 Hk0) as (q & Hq); exfalso; exact (uprov_spawns _ _ _ Hq).
    - intros y fy Hy; destruct (Lc y fy Hy) as [[-> ->]|[_ H0]]; [|exact (h_gf _ _ _ H y fy H0)].
      apply gf_nil; unfold uacc; cbn; rewrite Hl; apply uops_spawns.
    - intros k0 b Hb; destruct (h_inv _ _ _ H k0 b Hb) as (s0 & L & s & Hi & [Hs HL] & R & E).
      exists s0, L, s; split; [exact Hi|]; split; [split; [exact Hs|] | split; assumption].
      intros a t; rewrite HL, Item'; reflexivity.
    - (* EPInv, the hole now at [p] *)
      intros fx' Hfx'; rewrite Lp in Hfx'; injection Hfx' as <-; fold δ.
      intros m0 f0 Hm0; destruct (Lc m0 f0 Hm0) as [[-> ->]|[Hmp H0]].
      + unfold epl; cbn [life fcomp fp']; rewrite Hl; exists (map TSpawn (rev lp')); split.
        * apply (tr_g (G lp') lp' _ lp' []); [exact (G_body lp' Hk') | rewrite app_nil_r; reflexivity].
        * apply (corr_sp δ _ w ms _); apply (f2_mono (CompAt γ')); [|exact Fms].
          intros y cy Hy Hc0 fy Hfy; rewrite Ld, (proj2 (Nat.eqb_neq y p) (Mne y Hy)) in Hfy; exact (Hc0 fy Hfy).
      + apply (epl_mono δ0 δ _ _ (h_ep _ _ _ H fx Hx m0 f0 H0) eq_refl eq_refl).
        intros y Hin fy' Hy; rewrite Ld in Hy.
        destruct (Nat.eqb_spec y p) as [->|Hyp].
        * injection Hy as <-; exists fp; split; [cbn; unfold fupd; rewrite (proj2 (Nat.eqb_neq p x) ltac:(lia)); exact Hp | exact Hc].
        * rewrite Lk, (proj2 (Nat.eqb_neq y p) Hyp) in Hy.
          destruct (Nat.eq_dec y x) as [->|Hyx].
          -- exfalso; rewrite (h_so _ _ _ H m0 f0 x fx H0 Hin Hx) in Px; injection Px; auto.
          -- exists fy'; split; [cbn; unfold fupd; rewrite (proj2 (Nat.eqb_neq y x) Hyx); exact Hy | reflexivity].
    - (* SLInv: only a component changed *)
      assert (Lv : forall y, Live Σ γ y -> Live Σ γ' y).
      { intros y (fy & Hy & Hd); destruct (Nat.eq_dec y p) as [->|Hyp].
        - rewrite Hp in Hy; injection Hy as <-; exists fp'; split; [exact Lp | exact Hd].
        - exists fy; split; [exact (Lo y fy Hy Hyp) | exact Hd]. }
      split.
      + intros y fy m Hy Hin; destruct (Bk _ _ Hy) as (fy0 & Hy0 & _ & E & _); rewrite E in Hin |- *.
        destruct (sl_live _ _ SL y fy0 m Hy0 Hin) as [Hh|Hv]; [left; exact Hh | right; exact (Lv m Hv)].
      + intros y fy Hy; destruct (Bk _ _ Hy) as (fy0 & Hy0 & _ & E & _); rewrite E; exact (sl_nodup _ _ SL y fy0 Hy0).
      + intros y fy q Hy Hq; destruct (Bk _ _ Hy) as (fy0 & Hy0 & E & _); rewrite E in Hq; exact (sl_par _ _ SL y fy0 q Hy0 Hq).
  Qed.

  (** ** Climbing to the root

      [Up γ x anc r γ']: from the group [x] whose component just changed,
      retag each ancestor in turn, up to the root [r]. [anc] lists each
      ancestor's member list and the position of the child below it,
      parent first. Every ancestor is an Active group. *)
  Inductive Up : State -> nat -> list (list C * nat) -> nat -> State -> Prop :=
  | up_root γ x fx : fibers γ x = Some fx -> parent fx = None -> Up γ x [] x γ
  | up_step γ x fx p fp acc w lp k anc r γ' :
      fibers γ x = Some fx -> parent fx = Some p -> fibers γ p = Some fp -> life fp = Active Σ acc w ->
      fcomp fp = G lp -> Adm lp -> Adm (upd_nth k (fcomp fx) lp) -> nth_error (rev acc) k = Some (USpawn x) ->
      Up (setc γ p fp (G (upd_nth k (fcomp fx) lp))) p anc r γ' ->
      Up γ x ((lp, k) :: anc) r γ'.

  (** The root's component after the climb. *)
  Fixpoint lift (c : C) (anc : list (list C * nat)) : C :=
    match anc with [] => c | (lp, k) :: anc' => lift (G (upd_nth k c lp)) anc' end.

  Lemma up_inv (γ γ' : State) x anc r :
    Up γ x anc r γ' -> forall c, PInvH γ x c -> SLInv γ -> PInv γ' /\ SLInv γ'.
  Proof.
    induction 1 as [γ x fx Hx Px|γ x fx p fp acc w lp k anc r γ' Hx Px Hp Hl Hc Hk Hk2 Hj U IH]; intros c H SL.
    - split; [exact (pinvh_root γ x c fx H Hx Px) | exact SL].
    - destruct (retag_inv γ x c fx p fp acc w lp k H SL Hx Px Hp Hl Hc Hk Hk2 Hj) as [H1 SL1].
      exact (IH (G lp) H1 SL1).
  Qed.

  Lemma up_root_inv (γ γ' : State) x anc r fx :
    Up γ x anc r γ' -> fibers γ x = Some fx -> parent fx = None -> r = x /\ anc = [] /\ γ' = γ.
  Proof. intros U Hx Px; inversion U; subst; [auto | congruence]. Qed.

  Lemma up_le (γ γ' : State) x anc r :
    Up γ x anc r γ' -> (forall y fy q, fibers γ y = Some fy -> parent fy = Some q -> q < y) -> r <= x.
  Proof.
    induction 1 as [γ x fx Hx Px|γ x fx p fp acc w lp k anc r γ' Hx Px Hp Hl Hc Hk Hk2 Hj U IH]; intros Hpar; [lia|].
    pose proof (Hpar x fx p Hx Px).
    assert (Hpar' : forall y fy q, fibers (setc γ p fp (G (upd_nth k (fcomp fx) lp))) y = Some fy -> parent fy = Some q -> q < y).
    { intros y fy q Hy Hq; cbn in Hy; unfold fupd in Hy; destruct (Nat.eqb_spec y p) as [->|].
      - injection Hy as <-; exact (Hpar p fp q Hp Hq).
      - exact (Hpar y fy q Hy Hq). }
    pose proof (IH Hpar'); lia.
  Qed.

  (** What the climb does to fibers: the root changes component, the
      other roots stay, and so do the counter, the bindings, the logs and
      the names present. *)
  Lemma up_facts (γ γ' : State) x anc r fx :
    Up γ x anc r γ' -> fibers γ x = Some fx ->
    next γ' = next γ /\ binds γ' = binds γ /\
    (forall y, fibers γ' y = None <-> fibers γ y = None) /\
    (exists fr fr', fibers γ r = Some fr /\ fibers γ' r = Some fr' /\ parent fr = None /\
       parent fr' = None /\ disposed fr' = disposed fr /\ fcomp fr' = lift (fcomp fx) anc) /\
    (forall y fy, fibers γ y = Some fy -> parent fy = None -> y <> r -> fibers γ' y = Some fy) /\
    (forall y fy, fibers γ' y = Some fy -> parent fy = None -> y <> r -> fibers γ y = Some fy).
  Proof.
    intros U; revert fx.
    induction U as [γ x fx Hx Px|γ x fx p fp acc w lp k anc r γ' Hx Px Hp Hl Hc Hk Hk2 Hj U IH]; intros fx0 Hx0.
    - rewrite Hx in Hx0; injection Hx0 as <-.
      split; [reflexivity|]; split; [reflexivity|]; split; [tauto|]; split.
      + exists fx, fx; repeat split; auto.
      + split; intros y fy Hy _ _; exact Hy.
    - rewrite Hx in Hx0; injection Hx0 as <-.
      set (fp1 := mkFiber Σ (G (upd_nth k (fcomp fx) lp)) (parent fp) (disposed fp) (life fp)).
      set (γ1 := setc γ p fp (G (upd_nth k (fcomp fx) lp))).
      assert (L1 : forall y, fibers γ1 y = if Nat.eqb y p then Some fp1 else fibers γ y) by (intros; reflexivity).
      assert (Lp1 : fibers γ1 p = Some fp1) by (rewrite L1, Nat.eqb_refl; reflexivity).
      destruct (IH fp1 Lp1) as (En & Eb & Dom & (fr & fr' & Hr & Hr' & Pr & Pr' & Dr & Cr) & Ro & Rn).
      (* a root among the ancestors is the end of the climb *)
      assert (Proot : parent fp = None -> r = p) by (intros P0; exact (proj1 (up_root_inv _ _ _ _ _ _ U Lp1 P0))).
      split; [exact En|]; split; [exact Eb|]; split.
      { intros y; rewrite Dom, L1; destruct (Nat.eqb_spec y p) as [->|]; [rewrite Hp; split; discriminate | reflexivity]. }
      split.
      { rewrite L1 in Hr; destruct (Nat.eqb_spec r p) as [->|Hrp].
        - injection Hr as <-; exists fp, fr'; split; [exact Hp|]; split; [exact Hr'|]; split; [exact Pr|]; split; [exact Pr'|].
          split; [exact Dr | exact Cr].
        - exists fr, fr'; repeat split; auto. }
      split.
      + intros y fy Hy Py Hyr; apply Ro; [| exact Py | exact Hyr].
        rewrite L1; destruct (Nat.eqb_spec y p) as [->|]; [|exact Hy].
        rewrite Hp in Hy; injection Hy as <-; exfalso; exact (Hyr (eq_sym (Proot Py))).
      + intros y fy Hy Py Hyr; pose proof (Rn y fy Hy Py Hyr) as H1; rewrite L1 in H1.
        destruct (Nat.eqb_spec y p) as [->|]; [|exact H1].
        injection H1 as <-; exfalso; exact (Hyr (eq_sym (Proot Py))).
  Qed.

  (** The two group steps, completed by the climb, keep the core invariants. *)
  Theorem detach_inv (γ γ1 γ' : State) n j l anc r :
    PInv γ -> SLInv γ -> Detach γ n j l γ1 -> Up γ1 n anc r γ' -> PInv γ' /\ SLInv γ'.
  Proof.
    intros P SL D U; destruct (detach_invH γ γ1 n j l P SL D) as [H1 SL1].
    exact (up_inv γ1 γ' n anc r U (G l) H1 SL1).
  Qed.

  Theorem adopt_inv (γ γ1 γ' : State) n l c anc r :
    PInv γ -> SLInv γ -> Adopt γ n l c γ1 -> Up γ1 n anc r γ' -> PInv γ' /\ SLInv γ'.
  Proof.
    intros P SL A U; destruct (adopt_invH γ γ1 n l c P SL A) as [H1 SL1].
    exact (up_inv γ1 γ' n anc r U (G l) H1 SL1).
  Qed.

  (** ** Executions

      Orchestration inputs by insertion index, as in [Dynamic.v], and the
      group steps. A group input names the root [i] the group lies under
      and carries the path [anc] from the group up to that root (each
      ancestor's member list, and the child's position in it; [] when the
      group is the root), and the member list it expects. A group step is
      [Detach] or [Adopt] at the group, then the climb ([Up]) that retags
      every ancestor. So the current component of every inserted root is
      a function of the inputs ([gcomps]). *)
  Inductive GInput : Type :=
  | GIn (x : Input)
  | GDet (i : nat) (anc : list (list C * nat)) (j : nat) (l : list C)
  | GAdo (i : nat) (anc : list (list C * nat)) (l : list C) (c : C).

  Definition gin1 (x : GInput) : list Input := match x with GIn y => [y] | _ => [] end.
  Definition gins (ins : list GInput) : list Input := flat_map gin1 ins.

  Definition gupd (cs : list C) (x : GInput) : list C :=
    match x with
    | GIn (IIns c) => cs ++ [c]
    | GIn _ => cs
    | GDet i anc j l => upd_nth i (lift (G (remn j l)) anc) cs
    | GAdo i anc l c => upd_nth i (lift (G (l ++ [c])) anc) cs
    end.

  (** The current component of each inserted root, and those that survive. *)
  Definition gcomps (ins : list GInput) : list C := fold_left gupd ins [].
  Definition gscomps (ins : list GInput) : list C := keepi (live_ix (gins ins)) (gcomps ins) 0.

  Lemma gcomps_snoc ins x : gcomps (ins ++ [x]) = gupd (gcomps ins) x.
  Proof. unfold gcomps; rewrite fold_left_app; reflexivity. Qed.

  Lemma gins_snoc ins x : gins (ins ++ [x]) = gins ins ++ gin1 x.
  Proof. unfold gins; rewrite flat_map_app; cbn; rewrite app_nil_r; reflexivity. Qed.

  Inductive GDRun : State -> list nat -> list GInput -> State -> list nat -> Prop :=
  | gr_nil γ rs : GDRun γ rs [] γ rs
  | gr_life γ rs ins ℓ γ1 γ2 rs2 :
      is_lifecycle ℓ -> step γ ℓ = Some γ1 -> GDRun γ1 rs ins γ2 rs2 -> GDRun γ rs ins γ2 rs2
  | gr_orch γ rs x ins ℓ γ1 γ2 rs2 :
      olabel rs x = Some ℓ -> step γ ℓ = Some γ1 -> GDRun γ1 (radd Σ rs γ x) ins γ2 rs2 ->
      GDRun γ rs (GIn x :: ins) γ2 rs2
  | gr_det γ rs i anc j l n r ins γ1 γ2 γ3 rs2 :
      nth_error rs i = Some r -> Detach γ n j l γ1 -> Up γ1 n anc r γ2 -> GDRun γ2 rs ins γ3 rs2 ->
      GDRun γ rs (GDet i anc j l :: ins) γ3 rs2
  | gr_ado γ rs i anc l c n r ins γ1 γ2 γ3 rs2 :
      nth_error rs i = Some r -> Adopt γ n l c γ1 -> Up γ1 n anc r γ2 -> GDRun γ2 rs ins γ3 rs2 ->
      GDRun γ rs (GAdo i anc l c :: ins) γ3 rs2.

  (** Every execution of [Dynamic.v] is one. *)
  Lemma gcomps_map ins cs : fold_left gupd (map GIn ins) cs = cs ++ icomps ins.
  Proof.
    revert cs; induction ins as [|[c|i|i|i] ins IH]; intros cs; cbn; rewrite ?IH;
      try (rewrite app_nil_r; reflexivity); try reflexivity.
    rewrite <- app_assoc; reflexivity.
  Qed.

  Lemma gins_map ins : gins (map GIn ins) = ins.
  Proof. induction ins as [|x ins IH]; cbn; [reflexivity | f_equal; exact IH]. Qed.

  Lemma gscomps_map ins : gscomps (map GIn ins) = scomps ins.
  Proof. unfold gscomps, gcomps, scomps; rewrite gins_map, gcomps_map; reflexivity. Qed.

  Lemma drun_gdrun (γ γ' : State) rs ins rs' :
    DRun K_eq_dec Σ prog γ rs ins γ' rs' -> GDRun γ rs (map GIn ins) γ' rs'.
  Proof.
    induction 1 as [γ rs|γ rs ins ℓ γ1 γ2 rs2 Hl Hs _ IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs _ IH].
    - apply gr_nil.
    - exact (gr_life _ _ _ _ _ _ _ Hl Hs IH).
    - exact (gr_orch _ _ _ _ _ _ _ _ Ho Hs IH).
  Qed.

  (** ** The root ledger

      As [Dynamic.Ledger], with two changes: an index records the root's
      current component, which group steps change; and a root need not be
      in the ledger when it is retired: a detached member. *)
  Record GLedger (γ : State) (rs : list nat) (done : list GInput) : Prop := {
    gl_len : length rs = length (gcomps done);
    gl_nodup : NoDup rs;
    gl_lt : forall n, In n rs -> n < next γ;
    gl_dis : forall i, In (IDis i) (gins done) -> i < length rs;
    gl_at : forall i n, nth_error rs i = Some n ->
      (fibers γ n = None /\ In (IDis i) (gins done)) \/
      (exists f, fibers γ n = Some f /\ parent f = None /\
         nth_error (gcomps done) i = Some (fcomp f) /\ (disposed f = true <-> In (IDis i) (gins done)));
    gl_root : forall n f, fibers γ n = Some f -> parent f = None -> In n rs \/ disposed f = true
  }.

  Lemma gledger_init : GLedger (@init K Σ C) [] [].
  Proof.
    split; cbn; try (intros; contradiction); try reflexivity; [constructor | | ].
    - intros [|i] n E; discriminate.
    - intros n f E; discriminate.
  Qed.

  (** A name in the ledger that is present is a root. *)
  Lemma gl_rootof (γ : State) rs done n fn :
    GLedger γ rs done -> In n rs -> fibers γ n = Some fn -> parent fn = None.
  Proof.
    intros L Hin Hn; apply In_nth_error in Hin as [i Hi].
    destruct (gl_at _ _ _ L i n Hi) as [[N _]|(f & Hf & Pf & _)]; congruence.
  Qed.

  Lemma gledger_life (γ γ' : State) rs done ℓ :
    GLedger γ rs done -> PInv γ -> is_lifecycle ℓ -> step γ ℓ = Some γ' -> GLedger γ' rs done.
  Proof.
    intros L P Hl H.
    pose proof (sinv_wf _ _ _ _ _ (p_s _ _ _ _ _ P)) as W.
    destruct (rk_step K_eq_dec Σ prog Kb γ γ' ℓ P Hl H) as [RK1 RK2].
    pose proof (step_next K_eq_dec Σ prog γ γ' ℓ H) as Hnx.
    split; [exact (gl_len _ _ _ L) | exact (gl_nodup _ _ _ L) | | exact (gl_dis _ _ _ L) | |].
    - intros n Hn; pose proof (gl_lt _ _ _ L n Hn); lia.
    - intros i n Hn.
      pose proof (gl_lt _ _ _ L n (nth_error_In _ _ Hn)) as Hlt.
      destruct (gl_at _ _ _ L i n Hn) as [[N D]|(f & Hf & Pf & Cf & Df)].
      + left; split; [|exact D].
        destruct (fibers γ' n) as [f'|] eqn:E; [|reflexivity].
        destruct (new_fiber K_eq_dec Σ prog γ γ' ℓ n f' W H N E) as [-> _]; lia.
      + destruct (fibers γ' n) as [f'|] eqn:E.
        * right; exists f'.
          destruct (fiber_step K_eq_dec Σ prog γ γ' ℓ n f f' W H Hf E) as (Ec & Ep & _).
          assert (Pf' : parent f' = None) by congruence.
          destruct (RK1 n f' E Pf') as (f0 & H0 & _ & _ & D0).
          rewrite Hf in H0; injection H0 as <-.
          split; [reflexivity|]; split; [exact Pf'|]; split; [rewrite Ec; exact Cf|].
          rewrite <- D0; exact Df.
        * left; split; [reflexivity|]; apply Df.
          destruct (disposed f) eqn:Hd; [reflexivity|].
          destruct (RK2 n f Hf Pf Hd) as (f' & Hf' & _); congruence.
    - intros n f' Hn Hp; destruct (RK1 n f' Hn Hp) as (f & Hf & Pf & _ & Df).
      rewrite <- Df; exact (gl_root _ _ _ L n f Hf Pf).
  Qed.

  (** Rewriting one root's entry, keeping its component and parent. *)
  Lemma gledger_setf (γ : State) rs done x i n f f' :
    GLedger γ rs done -> nth_error rs i = Some n -> fibers γ n = Some f ->
    fcomp f' = fcomp f -> parent f' = parent f ->
    gupd (gcomps done) (GIn x) = gcomps done -> (forall j, In (IDis j) [x] -> j = i) ->
    (disposed f' = true <-> disposed f = true \/ In (IDis i) [x]) ->
    GLedger (set_fiber Σ γ n f') rs (done ++ [GIn x]).
  Proof.
    intros L Hn Hf Ec Ep Ex Hx Hd.
    assert (F : forall m, fibers (set_fiber Σ γ n f') m = if Nat.eqb m n then Some f' else fibers γ m)
      by (intros; reflexivity).
    assert (Di : forall j, In (IDis j) (gins (done ++ [GIn x])) <-> In (IDis j) (gins done) \/ (j = i /\ In (IDis j) [x])).
    { intros j; rewrite gins_snoc; cbn [gin1]; rewrite in_app_iff.
      split; [intros [A|A]; [left; exact A | right; split; [exact (Hx j A) | exact A]]|].
      intros [A|[_ A]]; [left | right]; exact A. }
    assert (Ic : gcomps (done ++ [GIn x]) = gcomps done) by (rewrite gcomps_snoc; exact Ex).
    split; [rewrite Ic; exact (gl_len _ _ _ L) | exact (gl_nodup _ _ _ L) | exact (gl_lt _ _ _ L) | | |].
    - intros j Hj; apply Di in Hj as [Hj|[-> _]]; [exact (gl_dis _ _ _ L j Hj)|].
      apply nth_error_Some; congruence.
    - intros j m Hm; rewrite F, Ic.
      destruct (Nat.eqb_spec m n) as [->|Hne].
      + assert (j = i) as ->.
        { apply (proj1 (NoDup_nth_error rs) (gl_nodup _ _ _ L) j i); [apply nth_error_Some | ]; congruence. }
        destruct (gl_at _ _ _ L i n Hn) as [[N _]|(f0 & Hf0 & Pf0 & Cf0 & Df0)]; [congruence|].
        rewrite Hf in Hf0; injection Hf0 as <-.
        right; exists f'; split; [reflexivity|]; split; [congruence|]; split; [congruence|].
        rewrite Hd, Df0, Di; split; [intros [A|A]; [left; exact A | right; split; [reflexivity | exact A]]|].
        intros [A|[_ A]]; [left | right]; exact A.
      + assert (Hji : j <> i) by (intros ->; congruence).
        destruct (gl_at _ _ _ L j m Hm) as [[N D]|(f0 & Hf0 & Pf0 & Cf0 & Df0)].
        * left; split; [exact N | apply Di; left; exact D].
        * right; exists f0; repeat split; try assumption.
          -- intros A; apply Di; left; apply Df0; exact A.
          -- intros A; apply Df0; apply Di in A as [A|[E _]]; [exact A | contradiction].
    - intros m fm Hm Hp; rewrite F in Hm.
      destruct (Nat.eqb_spec m n) as [->|]; [left; exact (nth_error_In _ _ Hn)|].
      exact (gl_root _ _ _ L m fm Hm Hp).
  Qed.

  Lemma gledger_orch (γ γ' : State) rs done x ℓ :
    GLedger γ rs done -> olabel rs x = Some ℓ -> step γ ℓ = Some γ' ->
    GLedger γ' (radd Σ rs γ x) (done ++ [GIn x]).
  Proof.
    intros L Ho H.
    destruct x as [c|i|i|i]; cbn [olabel] in Ho.
    - injection Ho as <-; cbn [Calculus.step] in H.
      destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      cbn [radd].
      assert (Ic : gcomps (done ++ [GIn (IIns c)]) = gcomps done ++ [c]) by (rewrite gcomps_snoc; reflexivity).
      pose proof (gl_lt _ _ _ L) as Lt.
      assert (Nin : ~ In (next γ) rs) by (intros A; pose proof (Lt _ A); lia).
      set (nf := mkFiber Σ c None false (Inactive Σ None)).
      assert (F : forall m, fibers (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ) (Some nf)))) m =
                            if Nat.eqb m (next γ) then Some nf else fibers γ m) by (intros; reflexivity).
      assert (Di : forall j, In (IDis j) (gins (done ++ [GIn (IIns c)])) <-> In (IDis j) (gins done)).
      { intros j; rewrite gins_snoc; cbn [gin1]; rewrite in_app_iff; cbn.
        split; [intros [A|[A|[]]]; [exact A | discriminate] | intros A; left; exact A]. }
      split.
      + rewrite Ic, !length_app, (gl_len _ _ _ L); reflexivity.
      + apply NoDup_app; [exact (gl_nodup _ _ _ L) | constructor; [intros [] | constructor] |].
        intros a A [<-|[]]; exact (Nin A).
      + intros n Hn; cbn; apply in_app_iff in Hn as [Hn|[<-|[]]]; [pose proof (Lt n Hn); lia | lia].
      + intros j Hj; apply Di in Hj; rewrite length_app; pose proof (gl_dis _ _ _ L j Hj); cbn; lia.
      + intros j n Hn; rewrite F, Di, Ic.
        destruct (Nat.lt_ge_cases j (length rs)) as [Hj|Hj].
        * rewrite nth_error_app1 in Hn by exact Hj.
          assert (Hne : n <> next γ) by (intros ->; exact (Nin (nth_error_In _ _ Hn))).
          rewrite (proj2 (Nat.eqb_neq n (next γ)) Hne).
          destruct (gl_at _ _ _ L j n Hn) as [A|(f & Hf & Pf & Cf & Df)]; [left; exact A|].
          right; exists f; repeat split; try assumption;
            [| intros A; apply Di; exact (proj1 Df A) | intros A; apply Df, Di; exact A].
          rewrite nth_error_app1; [exact Cf|]; rewrite <- (gl_len _ _ _ L); exact Hj.
        * rewrite nth_error_app2 in Hn by exact Hj.
          destruct (j - length rs) as [|q] eqn:Eq; cbn in Hn; [|destruct q; discriminate].
          injection Hn as <-; rewrite Nat.eqb_refl.
          right; exists nf; split; [reflexivity|]; split; [reflexivity|]; split.
          -- rewrite nth_error_app2 by (rewrite <- (gl_len _ _ _ L); exact Hj).
             rewrite <- (gl_len _ _ _ L), Eq; reflexivity.
          -- cbn; split; [discriminate | intros A; apply Di in A; pose proof (gl_dis _ _ _ L j A); lia].
      + intros n f Hn Hp; rewrite F in Hn.
        destruct (Nat.eqb_spec n (next γ)) as [->|]; [left; apply in_app_iff; right; left; reflexivity|].
        destruct (gl_root _ _ _ L n f Hn Hp) as [A|A]; [left; apply in_app_iff; left; exact A | right; exact A].
    - destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
      cbn [Calculus.step] in H; destruct (fibers γ n) as [f|] eqn:Hf; [|discriminate]; injection H as <-.
      apply (gledger_setf γ rs done _ i n f _ L Hn Hf); try reflexivity.
      + intros j [E|[]]; injection E as ->; reflexivity.
      + cbn; split; [intros _; right; left; reflexivity | reflexivity].
    - destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
      destruct (restart_shape K_eq_dec Σ prog γ γ' n H) as (f & acc & w & Hf & _ & _ & ->).
      apply (gledger_setf γ rs done _ i n f _ L Hn Hf); try reflexivity.
      + intros j [E|[]]; discriminate.
      + cbn; split; [intros A; left; exact A | intros [A|[E|[]]]; [exact A | discriminate]].
    - destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
      cbn [Calculus.step] in H; destruct (fibers γ n) as [f|] eqn:Hf; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate; injection H as <-.
      apply (gledger_setf γ rs done _ i n f _ L Hn Hf); try reflexivity.
      + intros j [E|[]]; discriminate.
      + cbn; split; [intros A; left; exact A | intros [A|[E|[]]]; [exact A | discriminate]].
  Qed.

  (** A group step: the root at index [i] changes component, the roots
      in the ledger stay, a new root is retired, the counter does not go
      down. *)
  Lemma gledger_group (γ γ' : State) rs done x i n f f' :
    GLedger γ rs done -> gin1 x = [] -> nth_error rs i = Some n -> fibers γ n = Some f ->
    fibers γ' n = Some f' -> parent f' = parent f -> disposed f' = disposed f ->
    gupd (gcomps done) x = upd_nth i (fcomp f') (gcomps done) ->
    next γ <= next γ' ->
    (forall y, In y rs -> y <> n -> fibers γ' y = fibers γ y) ->
    (forall y fy', fibers γ' y = Some fy' -> parent fy' = None -> y <> n ->
       disposed fy' = true \/ (fibers γ y = Some fy' /\ parent fy' = None)) ->
    GLedger γ' rs (done ++ [x]).
  Proof.
    intros L Gx Hn Hf Hf' Ep Ed Ex Hnx Hrs Hnew.
    assert (Di : gins (done ++ [x]) = gins done) by (rewrite gins_snoc, Gx, app_nil_r; reflexivity).
    assert (Ic : gcomps (done ++ [x]) = upd_nth i (fcomp f') (gcomps done)) by (rewrite gcomps_snoc; exact Ex).
    split.
    - rewrite Ic, upd_nth_len; exact (gl_len _ _ _ L).
    - exact (gl_nodup _ _ _ L).
    - intros y Hy; pose proof (gl_lt _ _ _ L y Hy); lia.
    - intros j Hj; rewrite Di in Hj; exact (gl_dis _ _ _ L j Hj).
    - intros j y Hy; rewrite Di, Ic.
      destruct (Nat.eq_dec y n) as [->|Hyn].
      + assert (j = i) as ->.
        { apply (proj1 (NoDup_nth_error rs) (gl_nodup _ _ _ L) j i); [apply nth_error_Some | ]; congruence. }
        destruct (gl_at _ _ _ L i n Hn) as [[N _]|(f0 & Hf0 & Pf0 & Cf0 & Df0)]; [congruence|].
        rewrite Hf in Hf0; injection Hf0 as <-.
        right; exists f'; split; [exact Hf'|]; split; [congruence|]; split.
        * apply upd_nth_same; rewrite <- (gl_len _ _ _ L); apply nth_error_Some; congruence.
        * rewrite Ed; exact Df0.
      + assert (Hji : j <> i) by (intros ->; congruence).
        rewrite (upd_nth_other _ _ _ _ (fun E => Hji (eq_sym E))), (Hrs y (nth_error_In _ _ Hy) Hyn).
        exact (gl_at _ _ _ L j y Hy).
    - intros y fy Hy Hp; destruct (Nat.eq_dec y n) as [->|Hyn]; [left; exact (nth_error_In _ _ Hn)|].
      destruct (Hnew y fy Hy Hp Hyn) as [D|[H0 P0]]; [right; exact D | exact (gl_root _ _ _ L y fy H0 P0)].
  Qed.

  (** ** Hypotheses, as for [Dynamic.dynamic_agree] *)
  Hypothesis HK : forall c, Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Hypothesis Total : forall c k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).
  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), (@CoPair K Σ C prog) k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After ((@CoPair K Σ C prog) k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), (@CoPair K Σ C prog) k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  (** ** Along an execution *)
  Lemma gdrun_inv (γ γ' : State) rs ins rs' done :
    GDRun γ rs ins γ' rs' -> GLedger γ rs done -> PInv γ -> SLInv γ ->
    GLedger γ' rs' (done ++ ins) /\ PInv γ' /\ SLInv γ'.
  Proof.
    intros R; revert done.
    induction R as [γ rs|γ rs ins ℓ γ1 γ2 rs2 Hl Hs R IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs R IH
                   |γ rs i anc j l n r ins γ1 γ2 γ3 rs2 Hn D U R IH|γ rs i anc l c n r ins γ1 γ2 γ3 rs2 Hn A U R IH];
      intros done L P SL.
    - rewrite app_nil_r; auto.
    - apply IH; [exact (gledger_life γ γ1 rs done ℓ L P Hl Hs)
                | exact (pinv_step K_eq_dec Σ prog Kb HK rank Hrank Total (wb_all _ Hwb) (ui_all _ HUI) (ti_all _ HTI) HRI HCom γ γ1 ℓ
                           (lifecycle_not_react ℓ Hl) P Hs)
                | exact (sl_step K_eq_dec Σ prog Kb γ γ1 ℓ P SL Hl Hs)].
    - replace (done ++ GIn x :: ins) with ((done ++ [GIn x]) ++ ins) by (rewrite <- app_assoc; reflexivity).
      apply IH; [exact (gledger_orch γ γ1 rs done x ℓ L Ho Hs)
                | exact (pinv_step K_eq_dec Σ prog Kb HK rank Hrank Total (wb_all _ Hwb) (ui_all _ HUI) (ti_all _ HTI) HRI HCom γ γ1 ℓ
                           (olabel_not_react rs x ℓ Ho) P Hs) |].
      destruct x as [c|i|i|i]; cbn [olabel] in Ho.
      + injection Ho as <-; exact (sl_insert K_eq_dec Σ prog Kb γ γ1 c P SL Hs).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        destruct (gl_at _ _ _ L i n Hn) as [[N _]|(f & Hf & Pf & _)].
        * cbn [Calculus.step] in Hs; rewrite N in Hs; discriminate.
        * exact (sl_dispose K_eq_dec Σ prog Kb γ γ1 n f P SL Hf Pf Hs).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        exact (sl_restart K_eq_dec Σ prog γ γ1 n SL Hs).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        exact (sl_reset K_eq_dec Σ prog γ γ1 n SL Hs).
    - replace (done ++ GDet i anc j l :: ins) with ((done ++ [GDet i anc j l]) ++ ins) by (rewrite <- app_assoc; reflexivity).
      destruct (detach_inv γ γ1 γ2 n j l anc r P SL D U) as [P2 SL2].
      apply IH; [|exact P2 | exact SL2].
      destruct (detach_invH γ γ1 n j l P SL D) as [_ SL1].
      destruct D as [f acc w m fm Hf Hl Hc Hk Hk2 Hj Hm].
      set (f1 := mkFiber Σ (G (remn j l)) (parent f) (disposed f) (Active Σ (rev (remn j (rev acc))) w)) in *.
      set (γ1 := detach_st γ n f m fm (remn j l) (rev (remn j (rev acc))) w) in *.
      assert (L1 : forall y, fibers γ1 y = if Nat.eqb y n then Some f1 else if Nat.eqb y m then Some (orphan fm) else fibers γ y)
        by (intros; reflexivity).
      assert (L1n : fibers γ1 n = Some f1) by (rewrite L1, Nat.eqb_refl; reflexivity).
      assert (Hmin : In (USpawn m) (acc_of (life f))).
      { pose proof (nth_error_In _ _ Hj) as H0; apply in_rev in H0; rewrite Hl; exact H0. }
      assert (Pm : parent fm = Some n) by exact (child_parent γ n f m fm (p_s _ _ _ _ _ P) Hf Hmin Hm).
      assert (Hnm : n < m) by exact (child_ne γ n f m fm (p_s _ _ _ _ _ P) SL Hf Hmin Hm).
      destruct (up_facts _ _ _ _ _ f1 U L1n) as (En & Eb & Dom & (fr & fr' & Hr & Hr' & Pr & Pr' & Dr & Cr) & Ro & Rn).
      pose proof (up_le _ _ _ _ _ U (sl_par _ _ SL1)) as Hrn.
      assert (Rn0 : parent f = None -> r = n) by (intros P0; exact (proj1 (up_root_inv _ _ _ _ _ _ U L1n P0))).
      assert (Hr0 : exists f0, fibers γ r = Some f0 /\ parent f0 = parent fr /\ disposed f0 = disposed fr).
      { rewrite L1 in Hr; destruct (Nat.eqb_spec r n) as [->|Hrn'].
        - injection Hr as <-; exists f; auto.
        - rewrite (proj2 (Nat.eqb_neq r m) ltac:(lia)) in Hr; exists fr; auto. }
      destruct Hr0 as (f0 & Hf0 & Pf0 & Df0).
      apply (gledger_group γ γ2 rs done (GDet i anc j l) i r f0 fr' L eq_refl Hn Hf0 Hr').
      + rewrite Pr', Pf0, Pr; reflexivity.
      + rewrite Dr, Df0; reflexivity.
      + cbn [gupd]; rewrite Cr; reflexivity.
      + rewrite En; apply le_n.
      + intros y Hy Hyr; destruct (fibers γ y) as [fy|] eqn:Ey.
        * pose proof (gl_rootof γ rs done y fy L Hy Ey) as Py.
          assert (Hyn : y <> n) by (intros ->; rewrite Hf in Ey; injection Ey as <-; exact (Hyr (eq_sym (Rn0 Py)))).
          assert (Hym : y <> m) by (intros ->; congruence).
          apply (Ro y fy); [rewrite L1, (proj2 (Nat.eqb_neq y n) Hyn), (proj2 (Nat.eqb_neq y m) Hym); exact Ey | exact Py | exact Hyr].
        * apply Dom; rewrite L1.
          rewrite (proj2 (Nat.eqb_neq y n) ltac:(congruence)), (proj2 (Nat.eqb_neq y m) ltac:(congruence)); exact Ey.
      + intros y fy' Hy Py Hyr; pose proof (Rn y fy' Hy Py Hyr) as H1; rewrite L1 in H1.
        destruct (Nat.eqb_spec y n) as [->|Hyn].
        * injection H1 as <-; exfalso; exact (Hyr (eq_sym (Rn0 Py))).
        * destruct (Nat.eqb_spec y m) as [->|Hym]; [injection H1 as <-; left; reflexivity | right; split; [exact H1 | exact Py]].
    - replace (done ++ GAdo i anc l c :: ins) with ((done ++ [GAdo i anc l c]) ++ ins) by (rewrite <- app_assoc; reflexivity).
      destruct (adopt_inv γ γ1 γ2 n l c anc r P SL A U) as [P2 SL2].
      apply IH; [|exact P2 | exact SL2].
      destruct (adopt_invH γ γ1 n l c P SL A) as [_ SL1].
      pose proof (sinv_wf _ _ _ _ _ (p_s _ _ _ _ _ P)) as W.
      destruct A as [f acc w Hf Hl Hd Hc Hk Hk2 Hcf].
      set (f1 := mkFiber Σ (G (l ++ [c])) (parent f) (disposed f) (Active Σ (USpawn (next γ) :: acc) w)) in *.
      set (γ1 := adopt_st γ n f c (l ++ [c]) acc w) in *.
      set (child := (mkFiber Σ c (Some n) false (Inactive Σ None) : Fiber)).
      assert (L1 : forall y, fibers γ1 y = if Nat.eqb y n then Some f1 else if Nat.eqb y (next γ) then Some child else fibers γ y)
        by (intros y; unfold γ1, adopt_st; cbn; unfold fupd; destruct (Nat.eqb y n); reflexivity).
      assert (L1n : fibers γ1 n = Some f1) by (rewrite L1, Nat.eqb_refl; reflexivity).
      assert (HnN : n < next γ) by exact (wf_names _ _ _ _ W n f Hf).
      destruct (up_facts _ _ _ _ _ f1 U L1n) as (En & Eb & Dom & (fr & fr' & Hr & Hr' & Pr & Pr' & Dr & Cr) & Ro & Rn).
      pose proof (up_le _ _ _ _ _ U (sl_par _ _ SL1)) as Hrn.
      assert (Rn0 : parent f = None -> r = n) by (intros P0; exact (proj1 (up_root_inv _ _ _ _ _ _ U L1n P0))).
      assert (Hr0 : exists f0, fibers γ r = Some f0 /\ parent f0 = parent fr /\ disposed f0 = disposed fr).
      { rewrite L1 in Hr; destruct (Nat.eqb_spec r n) as [->|Hrn'].
        - injection Hr as <-; exists f; auto.
        - rewrite (proj2 (Nat.eqb_neq r (next γ)) ltac:(lia)) in Hr; exists fr; auto. }
      destruct Hr0 as (f0 & Hf0 & Pf0 & Df0).
      apply (gledger_group γ γ2 rs done (GAdo i anc l c) i r f0 fr' L eq_refl Hn Hf0 Hr').
      + rewrite Pr', Pf0, Pr; reflexivity.
      + rewrite Dr, Df0; reflexivity.
      + cbn [gupd]; rewrite Cr; reflexivity.
      + rewrite En; cbn; lia.
      + intros y Hy Hyr; pose proof (gl_lt _ _ _ L y Hy) as HyN.
        destruct (fibers γ y) as [fy|] eqn:Ey.
        * pose proof (gl_rootof γ rs done y fy L Hy Ey) as Py.
          assert (Hyn : y <> n) by (intros ->; rewrite Hf in Ey; injection Ey as <-; exact (Hyr (eq_sym (Rn0 Py)))).
          apply (Ro y fy); [rewrite L1, (proj2 (Nat.eqb_neq y n) Hyn), (proj2 (Nat.eqb_neq y (next γ)) ltac:(lia)); exact Ey | exact Py | exact Hyr].
        * apply Dom; rewrite L1.
          rewrite (proj2 (Nat.eqb_neq y n) ltac:(congruence)), (proj2 (Nat.eqb_neq y (next γ)) ltac:(lia)); exact Ey.
      + intros y fy' Hy Py Hyr; pose proof (Rn y fy' Hy Py Hyr) as H1; rewrite L1 in H1.
        destruct (Nat.eqb_spec y n) as [->|Hyn].
        * injection H1 as <-; exfalso; exact (Hyr (eq_sym (Rn0 Py))).
        * destruct (Nat.eqb_spec y (next γ)) as [->|HyN]; [injection H1 as <-; discriminate | right; split; [exact H1 | exact Py]].
  Qed.

  (** ** Final roots *)
  Lemma gfinal_slab (γ : State) rs ins n f :
    GLedger γ rs ins -> settled Σ prog γ -> NoFailed Σ γ ->
    fibers γ n = Some f -> parent f = None ->
    nth_error (sroots rs (gins ins)) (slab rs (gins ins) n) = Some n /\
    nth_error (gscomps ins) (slab rs (gins ins) n) = Some (fcomp f).
  Proof.
    intros L St NF Hn Pn.
    destruct (settled_shape Σ prog γ n f St NF Hn) as [Hd _].
    assert (Hin : In n rs) by (destruct (gl_root _ _ _ L n f Hn Pn) as [A|A]; [exact A | congruence]).
    pose proof (nth_pos rs n Hin) as E.
    destruct (gl_at _ _ _ L _ n E) as [[N _]|(f0 & Hf0 & _ & Cf & Df)]; [congruence|].
    rewrite Hn in Hf0; injection Hf0 as <-.
    assert (Lv : live_ix (gins ins) (pos rs n) = true) by (apply live_ix_spec; intros A; apply Df in A; congruence).
    pose proof (keepi_nth (live_ix (gins ins)) rs 0 _ n E Lv) as En.
    assert (Es : slab rs (gins ins) n = cnt (live_ix (gins ins)) 0 (pos rs n)).
    { exact (pos_nth _ _ n (keepi_nodup _ _ _ (gl_nodup _ _ _ L)) En). }
    split; [rewrite Es; exact En|].
    unfold gscomps; rewrite Es; exact (keepi_nth (live_ix (gins ins)) (gcomps ins) 0 _ _ Cf Lv).
  Qed.

  Lemma gledger_rootinj (γ : State) rs ins :
    GLedger γ rs ins -> settled Σ prog γ -> NoFailed Σ γ -> RootInj Σ (slab rs (gins ins)) γ.
  Proof.
    intros L St NF n n' f f' Hn Pn Hn' Pn' E.
    destruct (gfinal_slab γ rs ins n f L St NF Hn Pn) as (A & _).
    destruct (gfinal_slab γ rs ins n' f' L St NF Hn' Pn') as (B & _).
    rewrite E in A; congruence.
  Qed.

  Lemma gledger_match (γ1 γ2 : State) rs1 rs2 ins1 ins2 :
    GLedger γ1 rs1 ins1 -> GLedger γ2 rs2 ins2 -> gscomps ins1 = gscomps ins2 ->
    settled Σ prog γ1 -> NoFailed Σ γ1 ->
    RootsMatch Σ (slab rs1 (gins ins1)) (slab rs2 (gins ins2)) γ1 γ2.
  Proof.
    intros L1 L2 Es St NF n f1 Hn Pn.
    destruct (gfinal_slab γ1 rs1 ins1 n f1 L1 St NF Hn Pn) as (_ & Cs).
    rewrite Es in Cs; unfold gscomps in Cs.
    destruct (keepi_surj _ _ _ _ _ Cs) as (i & Lv & Ci & Ei); cbn in Lv.
    assert (Hi : i < length rs2) by (rewrite (gl_len _ _ _ L2); apply nth_error_Some; congruence).
    destruct (nth_error rs2 i) as [n2|] eqn:E2; [|apply nth_error_None in E2; lia].
    destruct (gl_at _ _ _ L2 i n2 E2) as [[_ D]|(f2 & Hf2 & Pf2 & Cf2 & _)].
    { apply live_ix_spec in Lv; contradiction. }
    exists n2, f2; split; [exact Hf2|]; split; [exact Pf2|]; split.
    - pose proof (keepi_nth (live_ix (gins ins2)) rs2 0 i n2 E2 Lv) as En.
      change (slab rs2 (gins ins2) n2) with (pos (keepi (live_ix (gins ins2)) rs2 0) n2).
      rewrite (pos_nth _ _ n2 (keepi_nodup _ _ _ (gl_nodup _ _ _ L2)) En); exact Ci.
    - congruence.
  Qed.

  (** ** Confluence with group steps

      Two executions from the initial state, with orchestration inputs,
      group steps and lifecycle steps interleaved in any way, that end
      quiet with no failed fiber, agree up to renaming when their
      surviving roots have the same current components in the same
      order. A root is named by its position among the survivors. *)
  Theorem nested_agree ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    GDRun (@init K Σ C) [] ins1 γ1 rs1 -> GDRun (@init K Σ C) [] ins2 γ2 rs2 ->
    gscomps ins1 = gscomps ins2 ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 (gins ins1)) (slab rs2 (gins ins2)) γ1 γ2.
  Proof.
    intros R1 R2 Es Q1 Q2 NF1 NF2.
    assert (SL0 : SLInv (@init K Σ C)) by (split; intros; discriminate).
    destruct (gdrun_inv _ _ _ _ _ [] R1 gledger_init (pinv_init K_eq_dec Σ prog Kb) SL0) as (L1 & P1 & S1).
    destruct (gdrun_inv _ _ _ _ _ [] R2 gledger_init (pinv_init K_eq_dec Σ prog Kb) SL0) as (L2 & P2 & S2).
    cbn [app] in L1, L2.
    pose proof (quiet_final K_eq_dec Σ prog Kb rank Rb Hrank Hbnd γ1 P1 S1 Q1 NF1) as F1.
    pose proof (quiet_final K_eq_dec Σ prog Kb rank Rb Hrank Hbnd γ2 P2 S2 Q2 NF2) as F2.
    pose proof (proj1 (proj2 (proj1 F1))) as St1; pose proof (proj1 (proj2 (proj1 F2))) as St2.
    apply (final_agree K_eq_dec Σ prog Kb rank Rb Hrank Hbnd (wb_all _ Hwb) (ti_all _ HTI) HCom); try assumption.
    - exact (gledger_rootinj γ1 rs1 ins1 L1 St1 NF1).
    - exact (gledger_rootinj γ2 rs2 ins2 L2 St2 NF2).
    - exact (gledger_match γ1 γ2 rs1 rs2 ins1 ins2 L1 L2 Es St1 NF1).
    - exact (gledger_match γ2 γ1 rs2 rs1 ins2 ins1 L2 L1 (eq_sym Es) St2 NF2).
  Qed.

  (** Every state an execution reaches keeps the core invariants. *)
  Corollary nested_reachable ins (γ : State) rs :
    GDRun (@init K Σ C) [] ins γ rs -> PInv γ /\ SLInv γ.
  Proof.
    intros R; assert (SL0 : SLInv (@init K Σ C)) by (split; intros; discriminate).
    destruct (gdrun_inv _ _ _ _ _ [] R gledger_init (pinv_init K_eq_dec Σ prog Kb) SL0) as (_ & P & S'); auto.
  Qed.

  (** At a quiet state with no failed fiber the orphans are gone: every
      root is an inserted root that was not disposed. *)
  Corollary quiet_no_orphan ins (γ : State) rs n f :
    GDRun (@init K Σ C) [] ins γ rs -> quiet K_eq_dec Σ prog γ -> NoFailed Σ γ ->
    fibers γ n = Some f -> parent f = None ->
    In n rs /\ disposed f = false.
  Proof.
    intros R Q NF Hn Pn.
    assert (SL0 : SLInv (@init K Σ C)) by (split; intros; discriminate).
    destruct (gdrun_inv _ _ _ _ _ [] R gledger_init (pinv_init K_eq_dec Σ prog Kb) SL0) as (L & P & S').
    pose proof (proj1 (proj2 (proj1 (quiet_final K_eq_dec Σ prog Kb rank Rb Hrank Hbnd γ P S' Q NF)))) as St.
    destruct (settled_shape Σ prog γ n f St NF Hn) as [Hd _].
    destruct (gl_root _ _ _ L n f Hn Pn) as [A|A]; [auto | congruence].
  Qed.

  (** Whatever the history of inputs and group steps, the quiet state
      agrees with that of an execution that only inserts the surviving
      roots' current components, once each, in their order of insertion. *)
  Corollary nested_static ins (γ γs : State) rs rss :
    GDRun (@init K Σ C) [] ins γ rs -> DRun K_eq_dec Σ prog (@init K Σ C) [] (map IIns (gscomps ins)) γs rss ->
    quiet K_eq_dec Σ prog γ -> quiet K_eq_dec Σ prog γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    AgreeL Σ (slab rs (gins ins)) (slab rss (map IIns (gscomps ins))) γ γs.
  Proof.
    intros R Rs Q Qs NF NFs.
    pose proof (nested_agree ins _ γ γs rs rss R (drun_gdrun _ _ _ _ _ Rs)) as A.
    rewrite gins_map in A; apply A; try assumption.
    rewrite gscomps_map, scomps_static; reflexivity.
  Qed.

  (** ** The keyed diff of a group

      Walk the members [l] of a group, oldest first: keep the first member
      of each component of the new list [L], detach the others (at their
      current position); then adopt the components of [L] not kept, in the
      order of [L]. A member component carries its spec, so a changed
      config is another component, as in [Reconcile.v]. The group lies
      under the root at insertion index [i], along the path [anc]; it is
      that root when [anc = []]. *)
  Variable C_eq_dec : forall x y : C, {x = y} + {x <> y}.
  Local Notation inC := (inC C_eq_dec).

  Definition wanted (L kept : list C) (c : C) : bool := inC c L && negb (inC c kept).

  Fixpoint rkeep (L kept rest : list C) : list C :=
    match rest with
    | [] => kept
    | c :: r => if wanted L kept c then rkeep L (kept ++ [c]) r else rkeep L kept r
    end.

  (** The path after a step: each ancestor's list as [Up] left it, once
      the group's component is [c]. *)
  Fixpoint retag (anc : list (list C * nat)) (c : C) : list (list C * nat) :=
    match anc with
    | [] => []
    | (lp, k) :: a => (upd_nth k c lp, k) :: retag a (G (upd_nth k c lp))
    end.

  Lemma lift_retag anc : forall c c0, lift c (retag anc c0) = lift c anc.
  Proof.
    induction anc as [|[lp k] a IH]; intros c c0; cbn [retag lift]; [reflexivity|].
    rewrite IH, upd_nth_twice; reflexivity.
  Qed.

  (** Each step carries the path as the previous step left it. *)
  Fixpoint rdets (i : nat) anc (L kept rest : list C) : list GInput :=
    match rest with
    | [] => []
    | c :: r => if wanted L kept c then rdets i anc L (kept ++ [c]) r
                else GDet i anc (length kept) (kept ++ c :: r) :: rdets i (retag anc (G (kept ++ r))) L kept r
    end.

  Fixpoint rpath anc (L kept rest : list C) : list (list C * nat) :=
    match rest with
    | [] => anc
    | c :: r => if wanted L kept c then rpath anc L (kept ++ [c]) r else rpath (retag anc (G (kept ++ r))) L kept r
    end.

  Fixpoint radds (i : nat) anc (cur N : list C) : list GInput :=
    match N with [] => [] | c :: N' => GAdo i anc cur c :: radds i (retag anc (G (cur ++ [c]))) (cur ++ [c]) N' end.

  (** The surviving members, in their old order, and the new ones. *)
  Definition kept_of (l L : list C) : list C := rkeep L [] l.
  Definition new_of (l L : list C) : list C := filter (fun c => negb (inC c (kept_of l L))) L.

  Definition greconcile (i : nat) anc (l L : list C) : list GInput :=
    rdets i anc L [] l ++ radds i (rpath anc L [] l) (kept_of l L) (new_of l L).

  Lemma upd_nth_id {A} i (x : A) l : nth_error l i = Some x -> upd_nth i x l = l.
  Proof.
    revert i; induction l as [|a l IH]; intros [|i] E; cbn in E |- *; try discriminate.
    - injection E as ->; reflexivity.
    - f_equal; exact (IH i E).
  Qed.

  Lemma lift_rpath L r : forall anc kept c, lift c (rpath anc L kept r) = lift c anc.
  Proof.
    induction r as [|x r IH]; intros anc kept c; cbn [rpath]; [reflexivity|].
    destruct (wanted L kept x); rewrite IH; [reflexivity | apply lift_retag].
  Qed.

  Lemma rdets_gcomps i L r : forall anc kept cs,
    fold_left gupd (rdets i anc L kept r) (upd_nth i (lift (G (kept ++ r)) anc) cs) =
    upd_nth i (lift (G (rkeep L kept r)) anc) cs.
  Proof.
    induction r as [|c r IH]; intros anc kept cs; cbn [rdets rkeep].
    - rewrite app_nil_r; reflexivity.
    - destruct (wanted L kept c).
      + replace (kept ++ c :: r) with ((kept ++ [c]) ++ r) by (rewrite <- app_assoc; reflexivity); apply IH.
      + cbn [fold_left gupd]; rewrite upd_nth_twice, remn_mid.
        rewrite <- (lift_retag anc (G (kept ++ r)) (G (kept ++ r))), IH, lift_retag; reflexivity.
  Qed.

  Lemma radds_gcomps i N : forall anc cur cs,
    fold_left gupd (radds i anc cur N) (upd_nth i (lift (G cur) anc) cs) = upd_nth i (lift (G (cur ++ N)) anc) cs.
  Proof.
    induction N as [|c N IH]; intros anc cur cs; cbn [radds fold_left].
    - rewrite app_nil_r; reflexivity.
    - cbn [gupd]; rewrite upd_nth_twice.
      rewrite <- (lift_retag anc (G (cur ++ [c])) (G (cur ++ [c]))), IH, lift_retag, <- app_assoc; reflexivity.
  Qed.

  Lemma gins_greconcile i anc l L : gins (greconcile i anc l L) = [].
  Proof.
    unfold greconcile, gins; rewrite flat_map_app.
    assert (A : forall r anc kept, flat_map gin1 (rdets i anc L kept r) = []).
    { intros r; induction r as [|c r IH]; intros anc' kept; cbn; [reflexivity|].
      destruct (wanted L kept c); cbn; apply IH. }
    assert (B : forall N anc cur, flat_map gin1 (radds i anc cur N) = []).
    { intros N; induction N as [|c N IH]; intros anc' cur; cbn; [reflexivity | apply IH]. }
    rewrite A, B; reflexivity.
  Qed.

  Lemma gcomps_greconcile pre i anc l L :
    nth_error (gcomps pre) i = Some (lift (G l) anc) ->
    gcomps (pre ++ greconcile i anc l L) = upd_nth i (lift (G (kept_of l L ++ new_of l L)) anc) (gcomps pre).
  Proof.
    intros E; unfold gcomps at 1; rewrite fold_left_app; fold (gcomps pre).
    rewrite <- (upd_nth_id i _ (gcomps pre) E) at 1.
    unfold greconcile; rewrite fold_left_app.
    change l with ([] ++ l) at 1; rewrite rdets_gcomps.
    fold (kept_of l L); rewrite <- (lift_rpath L l anc [] (G (kept_of l L))), radds_gcomps, lift_rpath; reflexivity.
  Qed.

  (** What loading the reconciled configuration from scratch inserts: the
      surviving roots before the reconciliation, in their order, where the
      root above the group has the group replaced by [G (kept ++ N)]. *)
  Definition gscratch (pre : list GInput) (i : nat) anc (l L : list C) : list Input :=
    map IIns (keepi (live_ix (gins pre)) (upd_nth i (lift (G (kept_of l L ++ new_of l L)) anc) (gcomps pre)) 0).

  (** A reconciliation is complete once issued: an execution whose record
      ends with the group's keyed diff, once quiet with no failed fiber,
      agrees up to renaming with loading [gscratch] from scratch. The
      group may be nested in other groups at any depth. *)
  Theorem nested_complete pre i anc l L (γ γs : State) rs rss :
    GDRun (@init K Σ C) [] (pre ++ greconcile i anc l L) γ rs ->
    nth_error (gcomps pre) i = Some (lift (G l) anc) ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] (gscratch pre i anc l L) γs rss ->
    quiet K_eq_dec Σ prog γ -> quiet K_eq_dec Σ prog γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    AgreeL Σ (slab rs (gins pre)) (slab rss (gscratch pre i anc l L)) γ γs.
  Proof.
    intros R E Rs Q Qs NF NFs.
    assert (Gi : gins (pre ++ greconcile i anc l L) = gins pre)
      by (unfold gins; rewrite flat_map_app; fold (gins pre) (gins (greconcile i anc l L)); rewrite gins_greconcile, app_nil_r; reflexivity).
    assert (Es : gscomps (pre ++ greconcile i anc l L) =
                 keepi (live_ix (gins pre)) (upd_nth i (lift (G (kept_of l L ++ new_of l L)) anc) (gcomps pre)) 0)
      by (unfold gscomps; rewrite Gi, gcomps_greconcile by exact E; reflexivity).
    unfold gscratch in Rs |- *; rewrite <- Es in Rs |- *.
    pose proof (nested_static _ γ γs rs rss R Rs Q Qs NF NFs) as A; rewrite Gi in A; exact A.
  Qed.

  (** The group's new member list is the new list [L], up to the order:
      the kept members first, in their old order. *)
  Lemma rkeep_spec L r : forall kept, NoDup kept -> incl kept L ->
    NoDup (rkeep L kept r) /\ incl (rkeep L kept r) L /\ incl (rkeep L kept r) (kept ++ r).
  Proof.
    induction r as [|c r IH]; intros kept N I; cbn [rkeep].
    - rewrite app_nil_r; split; [exact N|]; split; [exact I | intros x H; exact H].
    - unfold wanted; destruct (inC c L && negb (inC c kept)) eqn:B.
      + apply andb_true_iff in B as [BL Bk]; apply negb_true_iff in Bk; apply inC_spec in BL.
        assert (N' : NoDup (kept ++ [c])).
        { apply NoDup_app; [exact N | constructor; [intros [] | constructor] |].
          intros x Hx [<-|[]]; apply (inC_spec C_eq_dec) in Hx; congruence. }
        assert (I' : incl (kept ++ [c]) L) by (intros x Hx; apply in_app_iff in Hx as [Hx|[<-|[]]]; auto).
        destruct (IH _ N' I') as (A & B & D); split; [exact A|]; split; [exact B|].
        intros x Hx; apply D in Hx; rewrite <- app_assoc in Hx; exact Hx.
      + destruct (IH _ N I) as (A & B0 & D); split; [exact A|]; split; [exact B0|].
        intros x Hx; apply D, in_app_iff in Hx as [Hx|Hx]; apply in_app_iff; [left; exact Hx | right; right; exact Hx].
  Qed.

  Lemma kept_sub l L : incl (kept_of l L) l.
  Proof.
    intros x Hx; destruct (rkeep_spec L l [] (NoDup_nil _) (fun y (H : In y []) => match H with end)) as (_ & _ & D).
    exact (D x Hx).
  Qed.

  Theorem reconcile_perm l L : NoDup L -> Permutation (kept_of l L ++ new_of l L) L.
  Proof.
    intros NL.
    destruct (rkeep_spec L l [] (NoDup_nil _) (fun y (H : In y []) => match H with end)) as (Nk & Ik & _).
    fold (kept_of l L) in Nk, Ik.
    eapply perm_trans; [|apply Permutation_sym, (perm_split (fun c => inC c (kept_of l L)) L)].
    apply Permutation_app_tail.
    apply NoDup_Permutation; [exact Nk | apply NoDup_filter; exact NL|].
    intros x; rewrite filter_In, inC_spec; split; [intros Hx; split; [exact (Ik x Hx) | exact Hx] | tauto].
  Qed.

  (** ** Running group steps by computation

      A checker for concrete executions: [grun] performs a script of
      lifecycle steps, orchestration inputs and group inputs (each group
      input with the name of the group's fiber), and [grun_sound] turns a
      successful run into a [GDRun]. [adm_b] decides admissibility. *)
  Variable adm_b : list C -> bool.
  Hypothesis Hadm : forall l, adm_b l = true -> Adm l.

  Inductive GLabel : Type := GL (ℓ : Label) | GX (n : nat) (x : GInput).

  Definition gl_ins (s : list GLabel) : list GInput := flat_map (fun g => match g with GL _ => [] | GX _ x => [x] end) s.

  Definition lc_b (ℓ : Label) : bool :=
    match ℓ with
    | LBegin _ | LStep _ | LDivert _ | LLeave _ | LUndo _ | LRetireChild _ | LUnloaded _ | LRemove _ => true
    | _ => false
    end.

  Lemma lc_b_spec ℓ : lc_b ℓ = true -> is_lifecycle ℓ.
  Proof. destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn; intros H; try discriminate; exists x; cbn; tauto. Qed.

  Definition ceqb (a b : C) : bool := if C_eq_dec a b then true else false.

  Lemma ceqb_spec a b : ceqb a b = true -> a = b.
  Proof. unfold ceqb; destruct (C_eq_dec a b); [auto | discriminate]. Qed.

  Definition spawn_at (acc : list Undo) (k x : nat) : bool :=
    match nth_error (rev acc) k with Some (Calculus.USpawn _ y) => Nat.eqb y x | _ => false end.

  Lemma spawn_at_spec acc k x : spawn_at acc k x = true -> nth_error (rev acc) k = Some (USpawn x).
  Proof.
    unfold spawn_at; destruct (nth_error (rev acc) k) as [[| |y]|]; try discriminate.
    intros E; apply Nat.eqb_eq in E; subst; reflexivity.
  Qed.

  Definition detach_f (γ : State) n j l : option State :=
    match fibers γ n with
    | Some f =>
        match life f with
        | Active _ acc w =>
            if ceqb (fcomp f) (G l) && adm_b l && adm_b (remn j l) then
              match nth_error (rev acc) j with
              | Some (Calculus.USpawn _ m) =>
                  match fibers γ m with
                  | Some fm => Some (detach_st γ n f m fm (remn j l) (rev (remn j (rev acc))) w)
                  | None => None
                  end
              | _ => None
              end
            else None
        | _ => None
        end
    | None => None
    end.

  Lemma detach_f_sound γ n j l γ' : detach_f γ n j l = Some γ' -> Detach γ n j l γ'.
  Proof.
    unfold detach_f; destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
    destruct (life f) as [|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
    destruct (ceqb (fcomp f) (G l)) eqn:E1; [|discriminate]; destruct (adm_b l) eqn:E2; [|discriminate];
      destruct (adm_b (remn j l)) eqn:E3; [|discriminate]; cbn [andb].
    destruct (nth_error (rev acc) j) as [[| |m]|] eqn:Hj; try discriminate.
    destruct (fibers γ m) as [fm|] eqn:Hm; [|discriminate]; intros [= <-].
    exact (dt_intro γ n j l f acc w m fm Hn Hl (ceqb_spec _ _ E1) (Hadm _ E2) (Hadm _ E3) Hj Hm).
  Qed.

  Definition adopt_f (γ : State) n l c : option State :=
    match fibers γ n with
    | Some f =>
        match life f with
        | Active _ acc w =>
            if negb (disposed f) && ceqb (fcomp f) (G l) && adm_b l && adm_b (l ++ [c])
               && negb (conflict K_eq_dec Σ prog γ c)
            then Some (adopt_st γ n f c (l ++ [c]) acc w) else None
        | _ => None
        end
    | None => None
    end.

  Lemma adopt_f_sound γ n l c γ' : adopt_f γ n l c = Some γ' -> Adopt γ n l c γ'.
  Proof.
    unfold adopt_f; destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
    destruct (life f) as [|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
    destruct (disposed f) eqn:E0; [discriminate|]; destruct (ceqb (fcomp f) (G l)) eqn:E1; [|discriminate];
      destruct (adm_b l) eqn:E2; [|discriminate]; destruct (adm_b (l ++ [c])) eqn:E3; [|discriminate];
      destruct (conflict K_eq_dec Σ prog γ c) eqn:E4; [discriminate|]; intros [= <-].
    exact (ad_intro γ n l c f acc w Hn Hl E0 (ceqb_spec _ _ E1) (Hadm _ E2) (Hadm _ E3) E4).
  Qed.

  Fixpoint up_f (γ : State) x anc : option (State * nat) :=
    match fibers γ x with
    | Some fx =>
        match anc, parent fx with
        | [], None => Some (γ, x)
        | (lp, k) :: a, Some p =>
            match fibers γ p with
            | Some fp =>
                match life fp with
                | Active _ acc w =>
                    if ceqb (fcomp fp) (G lp) && adm_b lp && adm_b (upd_nth k (fcomp fx) lp) && spawn_at acc k x
                    then up_f (setc γ p fp (G (upd_nth k (fcomp fx) lp))) p a else None
                | _ => None
                end
            | None => None
            end
        | _, _ => None
        end
    | None => None
    end.

  Lemma up_f_sound anc : forall γ x γ' r, up_f γ x anc = Some (γ', r) -> Up γ x anc r γ'.
  Proof.
    induction anc as [|[lp k] a IH]; intros γ x γ' r; cbn [up_f].
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (parent fx) eqn:Px; [discriminate|]; intros [= <- <-]; exact (up_root γ x fx Hx Px).
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (parent fx) as [p|] eqn:Px; [|discriminate].
      destruct (fibers γ p) as [fp|] eqn:Hp; [|discriminate].
      destruct (life fp) as [|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (ceqb (fcomp fp) (G lp)) eqn:E1; [|discriminate]; destruct (adm_b lp) eqn:E2; [|discriminate];
        destruct (adm_b (upd_nth k (fcomp fx) lp)) eqn:E3; [|discriminate];
        destruct (spawn_at acc k x) eqn:E4; [|discriminate]; cbn [andb]; intros U.
      exact (up_step γ x fx p fp acc w lp k a r γ' Hx Px Hp Hl (ceqb_spec _ _ E1) (Hadm _ E2) (Hadm _ E3)
               (spawn_at_spec _ _ _ E4) (IH _ _ _ _ U)).
  Qed.

  Fixpoint grun (γ : State) (rs : list nat) (s : list GLabel) : option (State * list nat) :=
    match s with
    | [] => Some (γ, rs)
    | GL ℓ :: t => if lc_b ℓ then match step γ ℓ with Some γ1 => grun γ1 rs t | None => None end else None
    | GX _ (GIn x) :: t =>
        match olabel rs x with
        | Some ℓ => match step γ ℓ with Some γ1 => grun γ1 (radd Σ rs γ x) t | None => None end
        | None => None
        end
    | GX n (GDet i anc j l) :: t =>
        match nth_error rs i, detach_f γ n j l with
        | Some r, Some γ1 =>
            match up_f γ1 n anc with
            | Some (γ2, r') => if Nat.eqb r' r then grun γ2 rs t else None
            | None => None
            end
        | _, _ => None
        end
    | GX n (GAdo i anc l c) :: t =>
        match nth_error rs i, adopt_f γ n l c with
        | Some r, Some γ1 =>
            match up_f γ1 n anc with
            | Some (γ2, r') => if Nat.eqb r' r then grun γ2 rs t else None
            | None => None
            end
        | _, _ => None
        end
    end.

  Theorem grun_sound s : forall γ rs γ' rs', grun γ rs s = Some (γ', rs') -> GDRun γ rs (gl_ins s) γ' rs'.
  Proof.
    induction s as [|[ℓ|n [x|i anc j l|i anc l c]] t IH]; intros γ rs γ' rs' H; cbn [grun gl_ins flat_map] in H |- *.
    - injection H as <- <-; apply gr_nil.
    - destruct (lc_b ℓ) eqn:E; [|discriminate]; destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      exact (gr_life _ _ _ _ _ _ _ (lc_b_spec ℓ E) Hs (IH _ _ _ _ H)).
    - destruct (olabel rs x) as [ℓ|] eqn:Ho; [|discriminate]; destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      exact (gr_orch _ _ _ _ _ _ _ _ Ho Hs (IH _ _ _ _ H)).
    - destruct (nth_error rs i) as [r|] eqn:Hr; [|discriminate].
      destruct (detach_f γ n j l) as [γ1|] eqn:Hd; [|discriminate].
      destruct (up_f γ1 n anc) as [[γ2 r']|] eqn:Hu; [|discriminate].
      destruct (Nat.eqb_spec r' r) as [->|]; [|discriminate].
      exact (gr_det _ _ _ _ _ _ _ _ _ _ _ _ _ Hr (detach_f_sound _ _ _ _ _ Hd) (up_f_sound _ _ _ _ _ Hu) (IH _ _ _ _ H)).
    - destruct (nth_error rs i) as [r|] eqn:Hr; [|discriminate].
      destruct (adopt_f γ n l c) as [γ1|] eqn:Hd; [|discriminate].
      destruct (up_f γ1 n anc) as [[γ2 r']|] eqn:Hu; [|discriminate].
      destruct (Nat.eqb_spec r' r) as [->|]; [|discriminate].
      exact (gr_ado _ _ _ _ _ _ _ _ _ _ _ _ _ Hr (adopt_f_sound _ _ _ _ _ Hd) (up_f_sound _ _ _ _ _ Hu) (IH _ _ _ _ H)).
  Qed.

  (** A [GDRun] of orchestration inputs only is a [DRun]. *)
  Lemma gdrun_drun (γ γ' : State) rs ins rs' :
    GDRun γ rs (map GIn ins) γ' rs' -> DRun K_eq_dec Σ prog γ rs ins γ' rs'.
  Proof.
    intros R; remember (map GIn ins) as gi eqn:E; revert ins E.
    induction R as [γ rs|γ rs gi ℓ γ1 γ2 rs2 Hl Hs R IH|γ rs x gi ℓ γ1 γ2 rs2 Ho Hs R IH
                   |γ rs i anc j l n r gi γ1 γ2 γ3 rs2 Hn D U R IH|γ rs i anc l c n r gi γ1 γ2 γ3 rs2 Hn A U R IH];
      intros ins E.
    - destruct ins; [apply dr_nil | discriminate].
    - exact (dr_life _ _ _ _ _ _ _ _ _ _ Hl Hs (IH ins E)).
    - destruct ins as [|y ins]; [discriminate|]; injection E as -> E.
      exact (dr_orch _ _ _ _ _ _ _ _ _ _ _ Ho Hs (IH ins E)).
    - destruct ins; discriminate.
    - destruct ins; discriminate.
  Qed.

  (** Quiet and failure-free states, checked by computation. *)
  Definition quiet_b (γ : State) : bool :=
    forallb (fun n => forallb (fun ℓ => match step γ ℓ with Some _ => false | None => true end) (lifecycle_labels n))
            (seq 0 (next γ)).

  Lemma quiet_b_spec (γ : State) : WF γ -> quiet_b γ = true -> quiet K_eq_dec Σ prog γ.
  Proof.
    intros W Q n ℓ Hin.
    destruct (Nat.lt_ge_cases n (next γ)) as [Hn|Hn].
    - unfold quiet_b in Q; rewrite forallb_forall in Q.
      specialize (Q n ltac:(apply in_seq; lia)); rewrite forallb_forall in Q; specialize (Q ℓ Hin).
      destruct (step γ ℓ); [discriminate | reflexivity].
    - assert (N : fibers γ n = None).
      { destruct (fibers γ n) as [f|] eqn:E; [|reflexivity]; pose proof (wf_names _ _ _ _ W n f E); lia. }
      exact (step_absent K_eq_dec Σ prog γ n ℓ N Hin).
  Qed.

  Definition nofail_b (γ : State) : bool :=
    forallb (fun n => match fibers γ n with Some f => match life f with Inactive _ (Some _) => false | _ => true end | None => true end)
            (seq 0 (next γ)).

  Lemma nofail_b_spec (γ : State) : WF γ -> nofail_b γ = true -> NoFailed Σ γ.
  Proof.
    intros W Q n f e Hn Hl.
    pose proof (wf_names _ _ _ _ W n f Hn) as Hlt.
    unfold nofail_b in Q; rewrite forallb_forall in Q; specialize (Q n ltac:(apply in_seq; lia)).
    rewrite Hn, Hl in Q; discriminate.
  Qed.
End Nested.
