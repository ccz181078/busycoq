From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.

Lemma link2 : leads w7 w11.
Proof. apply (section_ok (3071+3072) (6006+6007)); native_check_eq. Qed.
