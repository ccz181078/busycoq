From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 18991325608419 1 89860320992474) = Go 7705474686322 2 103620074559906.
Proof. native_cast_no_check (eq_refl (Go 7705474686322 2 103620074559906)). Qed.
