(* Trips 599,799,936 to 624,963,565. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_25 :
  section (3071+3072) 1899 w25 w26 = true.
Proof. native_check_eq. Qed.
