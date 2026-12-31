From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 98624971725858 2 200717071125050) = Go 272643948706751 1 29171994956873.
Proof. native_cast_no_check (eq_refl (Go 272643948706751 1 29171994956873)). Qed.
