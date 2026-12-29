(* Trips 197,149,508 to 222,306,560. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_09 :
  section (3070+3071) 3514 w09 w10 = true.
Proof. native_check_eq. Qed.
