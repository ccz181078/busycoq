(* Trips 624,963,565 to 650,123,410. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_26 :
  section (3071+3071) 2211 w26 w03 = true.
Proof. native_check_eq. Qed.
