From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 77610000526501 1 90615274162731) = Go 8765802088265 1 161933373379955.
Proof. native_cast_no_check (eq_refl (Go 8765802088265 1 161933373379955)). Qed.
