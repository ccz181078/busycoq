From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 1332480205250 2 105045265280365) = Go 18991325608419 1 89860320992474.
Proof. native_cast_no_check (eq_refl (Go 18991325608419 1 89860320992474)). Qed.
