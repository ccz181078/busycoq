(* Trips 524,297,369 to 549,468,436. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_22 :
  section (3072+3073) 1145 w22 w23 = true.
Proof. native_check_eq. Qed.
