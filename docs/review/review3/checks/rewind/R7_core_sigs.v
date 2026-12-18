(* Signatures of the core lemmas the rewind proofs rest on, for the
   "可加强之处" section: [pinv_step] needs no [NoSpawn] and excludes only
   [OReact]; [tinv_step] needs only [HK]; [wf_reachable] needs nothing;
   [exists_quiet] gives a quiet end for every [CInv] state. *)
From Cordis Require Import Preservation Termination Confluence Episode StateConf Ext.Rewind.
About pinv_step.
About cinv_step.
About tinv_step.
About wf_reachable.
About exists_quiet.
About lstep_effects.
