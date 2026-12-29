(* Trips 121,643,017 to 146,812,288. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_06 :
  section (3072+3072) 3445 w06 w07 = true.
Proof. native_check_eq. Qed.
