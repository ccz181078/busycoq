From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.

Lemma link6 : leads w23 w3.
Proof. apply (section_ok (3071+3072) (4030+4030)); native_check_eq. Qed.
