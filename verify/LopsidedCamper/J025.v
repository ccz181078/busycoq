From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 14848419364297 1 46999108962520) = Go 15074218720362 2 49247211009724.
Proof. native_cast_no_check (eq_refl (Go 15074218720362 2 49247211009724)). Qed.
