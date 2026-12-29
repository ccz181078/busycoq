(* Trips 499,133,261 to 524,297,369. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_21 :
  section (3071+3072) 2378 w21 w22 = true.
Proof. native_check_eq. Qed.
