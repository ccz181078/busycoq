From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 8765802088265 1 161933373379955) = Go 128572099912667 1 44600975535687.
Proof. native_cast_no_check (eq_refl (Go 128572099912667 1 44600975535687)). Qed.
