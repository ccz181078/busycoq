From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 192735764429885 1 12598029179768) = Go 20636839707083 1 187170856803031.
Proof. native_cast_no_check (eq_refl (Go 20636839707083 1 187170856803031)). Qed.
