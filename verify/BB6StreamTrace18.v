(* Trips 423,626,981 to 448,804,640. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_18 :
  section (3073+3073) 3641 w18 w19 = true.
Proof. native_check_eq. Qed.
