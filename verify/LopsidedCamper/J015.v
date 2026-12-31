From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 6460627542426 2 30647888168926) = Go 34102527041779 1 5479889484429.
Proof. native_cast_no_check (eq_refl (Go 34102527041779 1 5479889484429)). Qed.
