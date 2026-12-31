From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 153568665395655 1 163090684896888) = Go 123204082657195 1 195929167737289.
Proof. native_cast_no_check (eq_refl (Go 123204082657195 1 195929167737289)). Qed.
