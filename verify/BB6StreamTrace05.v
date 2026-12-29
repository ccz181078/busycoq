(* Trips 96,478,476 to 121,643,017. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_05 :
  section (3071+3072) 2811 w05 w06 = true.
Proof. native_check_eq. Qed.
