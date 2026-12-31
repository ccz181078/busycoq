From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 70709106253695 1 87620563977421) = Go 24552891356965 1 136250679602022.
Proof. native_cast_no_check (eq_refl (Go 24552891356965 1 136250679602022)). Qed.
