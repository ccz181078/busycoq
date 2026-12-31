From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 26586924014147 1 205959786735254) = Go 110627043212391 1 124393566850875.
Proof. native_cast_no_check (eq_refl (Go 110627043212391 1 124393566850875)). Qed.
