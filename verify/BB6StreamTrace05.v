From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.

Lemma link5 : leads w19 w23.
Proof. apply (section_ok (3072+3072) 498); native_check_eq. Qed.
