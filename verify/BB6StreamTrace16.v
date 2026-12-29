(* Trips 373,297,405 to 398,470,956. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_16 :
  section (3072+3073) 3629 w16 w17 = true.
Proof. native_check_eq. Qed.
