From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 37260078832370 2 126017392708901) = Go 41556192949218 2 124195180115994.
Proof. native_cast_no_check (eq_refl (Go 41556192949218 2 124195180115994)). Qed.
