From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 18410891047881 1 179501198003043) = Go 99909078800547 1 100476911880268.
Proof. native_cast_no_check (eq_refl (Go 99909078800547 1 100476911880268)). Qed.
