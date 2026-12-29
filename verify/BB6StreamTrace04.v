(* Trips 71,309,464 to 96,478,476. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_04 :
  section (3072+3072) 3186 w04 w05 = true.
Proof. native_check_eq. Qed.
