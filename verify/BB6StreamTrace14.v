(* Trips 322,973,499 to 348,140,983. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_14 :
  section (3072+3072) 1658 w14 w15 = true.
Proof. native_check_eq. Qed.
