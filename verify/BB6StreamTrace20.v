(* Trips 473,959,800 to 499,133,261. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_20 :
  section (3072+3073) 3539 w20 w21 = true.
Proof. native_check_eq. Qed.
