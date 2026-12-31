From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 11914461873%N (Go 258246047606674 2 64598052849462) = Halt.
Proof. native_cast_no_check (eq_refl (Halt)). Qed.
