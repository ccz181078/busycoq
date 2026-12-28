(* Trips 43,056,149 to 71,309,464. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_03 :
  section (3448+3449) 3201 w03 w04 = true.
Proof. native_check_eq. Qed.
