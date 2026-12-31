From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 30731438613135 1 199341371358025) = Go 26586924014147 1 205959786735254.
Proof. native_cast_no_check (eq_refl (Go 26586924014147 1 205959786735254)). Qed.
