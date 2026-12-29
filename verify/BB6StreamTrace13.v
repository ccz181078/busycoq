(* Trips 297,807,587 to 322,973,499. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_13 :
  section (3072+3072) 86 w13 w14 = true.
Proof. native_check_eq. Qed.
