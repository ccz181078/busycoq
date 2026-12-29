(* Trips 398,470,956 to 423,626,981. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Lemma stream106785_17 :
  section (3070+3071) 2487 w17 w18 = true.
Proof. native_check_eq. Qed.
