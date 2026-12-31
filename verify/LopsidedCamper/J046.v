From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 24134555985349 1 89664893913282) = Go 46051602346737 1 70221748786515.
Proof. native_cast_no_check (eq_refl (Go 46051602346737 1 70221748786515)). Qed.
