(* Trips 272,642,054 to 297,807,587. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_12 :
  section (3071+3072) 3803 w12 w13 = true.
Proof. native_check_eq. Qed.
