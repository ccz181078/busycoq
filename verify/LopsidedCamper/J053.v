From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 102974424512053 1 28142330850532) = Go 9872080931219 1 123718576938136.
Proof. native_cast_no_check (eq_refl (Go 9872080931219 1 123718576938136)). Qed.
