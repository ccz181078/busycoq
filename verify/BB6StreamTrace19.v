(* Trips 448,804,640 to 473,959,800. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_19 :
  section (3070+3071) 1622 w19 w20 = true.
Proof. native_check_eq. Qed.
