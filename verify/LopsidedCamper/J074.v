From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 7890773797424 2 175177907114463) = Go 11775551411231 1 173767030828864.
Proof. native_cast_no_check (eq_refl (Go 11775551411231 1 173767030828864)). Qed.
