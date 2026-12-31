From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 5704451007373 1 48721375934753) = Go 11606372338535 1 45293355392788.
Proof. native_cast_no_check (eq_refl (Go 11606372338535 1 45293355392788)). Qed.
