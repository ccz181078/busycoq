From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 15074218720362 2 49247211009724) = Go 41430102652851 1 25365227416848.
Proof. native_cast_no_check (eq_refl (Go 41430102652851 1 25365227416848)). Qed.
