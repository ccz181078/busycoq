From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 123204082657195 1 195929167737289) = Go 184476995359834 2 137130154855298.
Proof. native_cast_no_check (eq_refl (Go 184476995359834 2 137130154855298)). Qed.
