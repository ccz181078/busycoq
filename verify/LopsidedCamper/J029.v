From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 16455873889954 2 55287260110081) = Go 56627665012689 1 17589371133425.
Proof. native_cast_no_check (eq_refl (Go 56627665012689 1 17589371133425)). Qed.
