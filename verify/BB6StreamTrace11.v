(* Trips 247,471,215 to 272,642,054. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_11 :
  section (3072+3073) 917 w11 w12 = true.
Proof. native_check_eq. Qed.
