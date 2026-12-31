From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 274877906944%N (Go 184476995359834 2 137130154855298) = Go 258246047606674 2 64598052849462.
Proof. native_cast_no_check (eq_refl (Go 258246047606674 2 64598052849462)). Qed.
