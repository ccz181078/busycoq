From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 42275565450369 1 4728558568247) = Go 33438437326301 1 16039588091542.
Proof. native_cast_no_check (eq_refl (Go 33438437326301 1 16039588091542)). Qed.
