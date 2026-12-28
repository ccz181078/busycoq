(* Trips 574,634,141 to 599,799,936. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_24 :
  section (3071+3072) 4065 w24 w25 = true.
Proof. native_check_eq. Qed.
