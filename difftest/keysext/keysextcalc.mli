
type __ = Obj.t

val negb : bool -> bool

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val app : 'a1 list -> 'a1 list -> 'a1 list

val add : int -> int -> int

module Nat :
 sig
  val max : int -> int -> int
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : int -> int -> int list

val nth_error : 'a1 list -> int -> 'a1 option

val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val find : ('a1 -> bool) -> 'a1 list -> 'a1 option

type service =
  __ -> int -> __ -> ((__ * (__ -> __)) * __) option
  (* singleton inductive, whose constructor was Build_Service *)

type st = __

type op = __

type out = __

type ('k, 'c) prog =
| PDone
| PFail
| POp of 'k * op * (out -> ('k, 'c) prog)
| PProvide of 'k * st * ('k, 'c) prog
| PSpawn of 'c * ('k, 'c) prog

type ('k, 'c) component = { deps : 'k list; provs : 'k list;
                            body : ('k, 'c) prog; reacts : 'c list }

type err =
| EUser
| EOp
| EUnresolved
| EConflict

type 'k undo =
| UOp of 'k * int * int * (st -> st)
| UProv of 'k * int
| USpawn of int

type 'k view = ('k * int) list

type ('k, 'c) life =
| Inactive of err option
| Loading of ('k, 'c) prog * 'k undo list * 'k view
| Active of 'k undo list * 'k view
| Unloading of 'k undo list * 'k view * err option

type ('k, 'c) fiber = { comp : 'c; parent : int option; disposed : bool;
                        life0 : ('k, 'c) life }

val comp : service -> ('a1, 'a2) fiber -> 'a2

val parent : service -> ('a1, 'a2) fiber -> int option

val disposed : service -> ('a1, 'a2) fiber -> bool

val life0 : service -> ('a1, 'a2) fiber -> ('a1, 'a2) life

type binding = { pid : int; owner : int; bst : st }

type ('k, 'c) state = { next : int; fibers : (int -> ('k, 'c) fiber option);
                        binds : ('k -> binding option);
                        oplog : (int -> op option);
                        inilog : (int -> st option) }

val next : service -> ('a1, 'a2) state -> int

val fibers : service -> ('a1, 'a2) state -> int -> ('a1, 'a2) fiber option

val binds : service -> ('a1, 'a2) state -> 'a1 -> binding option

val init : service -> ('a1, 'a2) state

val keqb : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> bool

val kmem : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val overlaps : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val fupd :
  service -> (int -> ('a1, 'a2) fiber option) -> int -> ('a1, 'a2) fiber
  option -> int -> ('a1, 'a2) fiber option

val bupd :
  ('a1 -> 'a1 -> bool) -> service -> ('a1 -> binding option) -> 'a1 ->
  binding option -> 'a1 -> binding option

val names : service -> ('a1, 'a2) state -> int list

val is_active : service -> ('a1, 'a2) life -> bool

val is_installed : service -> ('a1, 'a2) life -> bool

val view_of : service -> ('a1, 'a2) life -> 'a1 view

val view_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 view -> 'a1 view -> bool

val lookup_view : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 view -> int option

val visible : service -> ('a1, 'a2) state -> 'a1 -> int option

val resolve : service -> ('a1, 'a2) state -> 'a1 list -> 'a1 view option

val target :
  service -> ('a2 -> ('a1, 'a2) component) -> ('a1, 'a2) state -> int -> 'a1
  view option

val target_is :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) component) -> ('a1,
  'a2) state -> int -> 'a1 view -> bool

val may_step :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) component) -> ('a1,
  'a2) state -> int -> ('a1, 'a2) prog -> 'a1 view -> bool

val resolves : service -> ('a1, 'a2) state -> int -> int -> bool

val relied : service -> ('a1, 'a2) state -> int -> int -> bool

val held : service -> ('a1, 'a2) state -> int -> 'a1 undo list -> bool

val has_child : service -> ('a1, 'a2) state -> int -> bool

val conflict :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) component) -> ('a1,
  'a2) state -> 'a2 -> bool

val with_fibers :
  service -> ('a1, 'a2) state -> (int -> ('a1, 'a2) fiber option) -> ('a1,
  'a2) state

val with_binds :
  service -> ('a1, 'a2) state -> ('a1 -> binding option) -> ('a1, 'a2) state

val bump : service -> ('a1, 'a2) state -> ('a1, 'a2) state

val log_op : service -> ('a1, 'a2) state -> int -> op -> ('a1, 'a2) state

val log_ini : service -> ('a1, 'a2) state -> int -> st -> ('a1, 'a2) state

val set_fiber :
  service -> ('a1, 'a2) state -> int -> ('a1, 'a2) fiber -> ('a1, 'a2) state

val set_life :
  service -> ('a1, 'a2) state -> int -> ('a1, 'a2) fiber -> ('a1, 'a2) life
  -> ('a1, 'a2) state

type 'c label =
| OInsert of 'c
| ODispose of int
| OReset of int
| LBegin of int
| LStep of int
| LDivert of int
| LLeave of int
| LUndo of int
| LRetireChild of int
| LUnloaded of int
| LRemove of int
| OReact of int * int
| ORestart of int

val load_step :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) component) -> ('a1,
  'a2) state -> int -> ('a1, 'a2) fiber -> ('a1, 'a2) prog -> 'a1 undo list
  -> 'a1 view -> ('a1, 'a2) state

val undo_step :
  ('a1 -> 'a1 -> bool) -> service -> ('a1, 'a2) state -> int -> ('a1, 'a2)
  fiber -> 'a1 undo -> 'a1 undo list -> 'a1 view -> err option -> ('a1, 'a2)
  state option

val step :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) component) -> ('a1,
  'a2) state -> 'a2 label -> ('a1, 'a2) state option

val lifecycle_labels : int -> 'a1 label list

type 'cb lOp =
| LOn of 'cb
| LPrepend of 'cb

val remove_first : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> 'a1 list

val lrun :
  ('a1 -> 'a1 -> bool) -> 'a1 lOp -> int -> 'a1 list -> (('a1 list * ('a1
  list -> 'a1 list)) * unit) option

val listeners : ('a1 -> 'a1 -> bool) -> service

type seg =
| Rt of int
| Sp of int
| Re of int * int

type scope = seg list

val seg_eq_dec : seg -> seg -> bool

val scope_eq_dec : scope -> scope -> bool

type 'n key = scope * 'n

val key_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 key -> 'a1 key -> bool

val neqb : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> bool

val nmem : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val scope_eqb : scope -> scope -> bool

type 'n dep =
| Local of 'n
| Global of 'n

val dname : 'a1 dep -> 'a1

type ('n, 'c) xComponent = { xdeps : 'n dep list; xprivs : 'n list;
                             xexports : 'n list; xprio : ('n -> int);
                             xbody : ('n, 'c) prog; xreacts : 'c list;
                             xinst : int }

type 'n env = ('n * scope) list

val assoc : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 env -> scope option

val assoc_or : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 env -> scope

type ('n, 'c) xC = { base : 'c; scope0 : scope; env0 : 'n env; sel : 
                     'n env; tick : int }

val base : ('a1, 'a2) xC -> 'a2

val scope0 : ('a1, 'a2) xC -> scope

val sel : ('a1, 'a2) xC -> 'a1 env

val xprovs : service -> ('a2 -> ('a1, 'a2) xComponent) -> 'a2 -> 'a1 list

val dkey : ('a1 -> 'a1 -> bool) -> ('a1, 'a2) xC -> 'a1 dep -> 'a1 key

val keyof :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1,
  'a2) xC -> 'a1 -> 'a1 key

val child_env :
  service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1, 'a2) xC -> 'a1 env

val omap : ('a1 -> 'a2 option) -> 'a1 list -> 'a2 list

val globals : service -> ('a2 -> ('a1, 'a2) xComponent) -> 'a2 -> 'a1 list

val inherit0 :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1,
  'a2) xC -> 'a2 -> 'a1 env

val child :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1,
  'a2) xC -> seg -> 'a2 -> ('a1, 'a2) xC

val lift :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1,
  'a2) xC -> int -> ('a1, 'a2) prog -> ('a1 key, ('a1, 'a2) xC) prog

val handlers :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1,
  'a2) xC -> int -> 'a2 list -> ('a1, 'a2) xC list

val prog' :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1,
  'a2) xC -> ('a1 key, ('a1, 'a2) xC) component

val candidate :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1
  key, ('a1, 'a2) xC) state -> 'a1 -> int -> (scope * int) option

val candidates :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1
  key, ('a1, 'a2) xC) state -> 'a1 -> (scope * int) list

val select :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1
  key, ('a1, 'a2) xC) state -> 'a1 -> scope option

val selected :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1
  key, ('a1, 'a2) xC) state -> 'a1 -> bool

val all_selected :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1
  key, ('a1, 'a2) xC) state -> 'a2 -> bool

val choose :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1
  key, ('a1, 'a2) xC) state -> 'a2 -> 'a1 env

val ns_eq_dec : ('a1 -> 'a1 -> bool) -> ('a1 * scope) -> ('a1 * scope) -> bool

val fresh :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1
  key, ('a1, 'a2) xC) state -> ('a1 key, ('a1, 'a2) xC) fiber -> bool

val recomp :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1
  key, ('a1, 'a2) xC) state -> int -> ('a1 key, ('a1, 'a2) xC) fiber -> ('a1
  key, ('a1, 'a2) xC) state

val retick :
  service -> ('a1 key, ('a1, 'a2) xC) state -> int -> ('a1 key, ('a1, 'a2)
  xC) fiber -> ('a1 key, ('a1, 'a2) xC) state

val taken : service -> ('a1 key, ('a1, 'a2) xC) state -> int -> bool

val klab :
  service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1 key, ('a1, 'a2) xC) state
  -> 'a2 label -> ('a1, 'a2) xC label

val kstep :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) xComponent) -> ('a1
  key, ('a1, 'a2) xC) state -> 'a2 label -> ('a1 key, ('a1, 'a2) xC) state
  option

type ('n, 'c) oComponent = { odeps : 'n dep list; oopt : 'n list;
                             oprivs : 'n list; oexports : 'n list;
                             oprio : ('n -> int);
                             obody : (('n -> bool) -> ('n, 'c) prog);
                             oreacts : 'c list; oinst : int }

type ('n, 'c) c' = 'c * 'n list

val olift : service -> ('a1, 'a2) prog -> ('a1, ('a1, 'a2) c') prog

val chosen :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) oComponent) -> 'a2 ->
  'a1 list -> 'a1 list

val xprog' :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) oComponent) -> ('a1,
  'a2) c' -> ('a1, ('a1, 'a2) c') xComponent

val present :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) oComponent) -> ('a1
  key, ('a1, ('a1, 'a2) c') xC) state -> 'a2 -> 'a1 list

val parent_sel :
  service -> ('a1 key, ('a1, ('a1, 'a2) c') xC) state -> ('a1 key, ('a1,
  ('a1, 'a2) c') xC) fiber -> 'a1 env

val resolved_in : ('a1 -> 'a1 -> bool) -> 'a1 env -> 'a1 -> bool

val expected :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) oComponent) -> ('a1
  key, ('a1, ('a1, 'a2) c') xC) state -> ('a1 key, ('a1, ('a1, 'a2) c') xC)
  fiber -> 'a1 list

val ofresh :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) oComponent) -> ('a1
  key, ('a1, ('a1, 'a2) c') xC) state -> ('a1 key, ('a1, ('a1, 'a2) c') xC)
  fiber -> bool

val orecomp :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) oComponent) -> ('a1
  key, ('a1, ('a1, 'a2) c') xC) state -> int -> ('a1 key, ('a1, ('a1, 'a2)
  c') xC) fiber -> ('a1 key, ('a1, ('a1, 'a2) c') xC) state

val olab : 'a2 label -> ('a1, 'a2) c' label

val kostep :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2) oComponent) -> ('a1
  key, ('a1, ('a1, 'a2) c') xC) state -> 'a2 label -> ('a1 key, ('a1, ('a1,
  'a2) c') xC) state option

type ('n, 'c, 'e) iComponent = { ideps : 'n dep list; iprivs : 'n list;
                                 iexports : 'n list; iprio : ('n -> int);
                                 ibody : ('n, 'c) prog;
                                 ireacts : ('e -> 'c) list; iinst : int }

val tableE :
  service -> ('a2 -> ('a1, 'a2, 'a3) iComponent) -> 'a3 option -> 'a2 ->
  ('a1, 'a2) xComponent

val reaction_scope : scope -> bool

val unresolved : ('a1 * scope) -> bool

val own_sel :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2, 'a3) iComponent) ->
  ('a1 key, ('a1, 'a2) xC) state -> 'a1 env -> 'a1 env

val own :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2, 'a3) iComponent) ->
  ('a1 key, ('a1, 'a2) xC) state -> int -> ('a1 key, ('a1, 'a2) xC) fiber ->
  ('a1 key, ('a1, 'a2) xC) state

type ('c, 'e) kILabel =
| KCore of 'c label
| KReact of int * int * 'e

val kistep :
  ('a1 -> 'a1 -> bool) -> service -> ('a2 -> ('a1, 'a2, 'a3) iComponent) ->
  ('a1 key, ('a1, 'a2) xC) state -> ('a2, 'a3) kILabel -> ('a1 key, ('a1,
  'a2) xC) state option

val _UU03a3_L : service

type kProg = (int, int) prog

type kKey = scope * int

val kput : int -> int -> kProg -> kProg

val kprovide : int -> kProg -> kProg

val kspawn : int -> kProg -> kProg

val kdone : kProg

val klocal : int -> int dep

val kglobal : int -> int dep

val kprio : (int * int) list -> int -> int

val xinstr : (kKey, 'a1) prog -> (int * kKey option) * int list

val xbinding : (kKey, 'a1) state -> scope -> int -> (int * int list) option

type oComp = (int, int) oComponent

type oXC = (int, (int, int) c') xC

type oState = (kKey, oXC) state

val kocomp :
  int dep list -> int list -> int list -> int list -> (int * int) list ->
  kProg -> kProg -> int -> oComp

val koinit : oState

val kostep' : (int -> oComp) -> oState -> int label -> oState option

val koenabled : (int -> oComp) -> oState -> int label list

type iComp = (int, int, int) iComponent

type iXC = (int, int) xC

type iState = (kKey, iXC) state

val kicomp :
  int dep list -> int list -> int list -> (int * int) list -> kProg -> int
  list -> int -> iComp

val kiinit : iState

val kistep' : (int -> iComp) -> iState -> (int, int) kILabel -> iState option

val kicore : int label -> (int, int) kILabel

val kireact : int -> int -> int -> (int, int) kILabel

val kienabled : (int -> iComp) -> iState -> int label list
