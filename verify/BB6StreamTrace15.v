(* Trips 348,140,983 to 373,297,405. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_15 :
  section (3070+3071) 2884 w15 w16 = true.
Proof. native_check_eq. Qed.
