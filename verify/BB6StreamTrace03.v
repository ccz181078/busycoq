From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.

Lemma link3 : leads w11 w15.
Proof. apply (section_ok (3072+3072) (3235+3235)); native_check_eq. Qed.
