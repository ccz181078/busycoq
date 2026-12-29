(* Trips 20,983,026 to 43,056,149. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_02 :
  section (2694+2694) 3873 w02 w03 = true.
Proof. native_check_eq. Qed.
