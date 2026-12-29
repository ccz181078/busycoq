From BusyCoq Require Import Individual62 BB6StreamEngine.
Import Stream106785.
Local Close Scope sym_scope.

Lemma link1 : leads w3 w7.
Proof. apply (section_ok (3166+3166) (6324+6325)); native_check_eq. Qed.
