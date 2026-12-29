(* Trips 146,812,288 to 171,980,734. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_07 :
  section (3072+3072) 2620 w07 w08 = true.
Proof. native_check_eq. Qed.
