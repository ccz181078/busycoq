From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 1235590089559 1 3712211384197) = Go 5649816479647 1 1771886193675.
Proof. native_cast_no_check (eq_refl (Go 5649816479647 1 1771886193675)). Qed.
