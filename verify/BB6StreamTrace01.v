(* Trips 8,915 to 20,983,026. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_01 :
  section (2560+2560) 2589 w01 w02 = true.
Proof. native_check_eq. Qed.
