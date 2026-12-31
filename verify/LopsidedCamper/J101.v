From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 121320331184975 1 128543687174916) = Go 171021176655210 2 81316742943691.
Proof. native_cast_no_check (eq_refl (Go 171021176655210 2 81316742943691)). Qed.
