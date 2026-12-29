From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.

Lemma link4 : leads w15 w19.
Proof. apply (section_ok (3072+3072) 359); native_check_eq. Qed.
