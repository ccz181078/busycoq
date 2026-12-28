(* Trips 222,306,560 to 247,471,215. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_10 :
  section (3071+3072) 2925 w10 w11 = true.
Proof. native_check_eq. Qed.
