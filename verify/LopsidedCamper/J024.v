From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 2296994705311 1 57076633206018) = Go 14848419364297 1 46999108962520.
Proof. native_cast_no_check (eq_refl (Go 14848419364297 1 46999108962520)). Qed.
