From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 276457980030683 1 5566749848751) = Go 135746148393963 1 148752483662370.
Proof. native_cast_no_check (eq_refl (Go 135746148393963 1 148752483662370)). Qed.
