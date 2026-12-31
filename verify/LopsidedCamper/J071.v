From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 85343706716762 2 90303270659220) = Go 107232449416337 1 70888430699177.
Proof. native_cast_no_check (eq_refl (Go 107232449416337 1 70888430699177)). Qed.
