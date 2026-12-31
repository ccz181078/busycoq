From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 135746148393963 1 148752483662370) = Go 138275282678977 1 148697251046682.
Proof. native_cast_no_check (eq_refl (Go 138275282678977 1 148697251046682)). Qed.
