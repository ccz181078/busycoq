From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 2947032382169 1 41583189320779) = Go 42275565450369 1 4728558568247.
Proof. native_cast_no_check (eq_refl (Go 42275565450369 1 4728558568247)). Qed.
