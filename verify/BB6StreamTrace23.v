(* Trips 549,468,436 to 574,634,141. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_23 :
  section (3071+3072) 3975 w23 w24 = true.
Proof. native_check_eq. Qed.
