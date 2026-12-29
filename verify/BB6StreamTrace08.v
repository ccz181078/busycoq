(* Trips 171,980,734 to 197,149,508. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_08 :
  section (3072+3072) 2948 w08 w09 = true.
Proof. native_check_eq. Qed.
