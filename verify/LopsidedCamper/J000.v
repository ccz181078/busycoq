From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 0 1 0) = Go 458222115325 1 2015678747475.
Proof. native_cast_no_check (eq_refl (Go 458222115325 1 2015678747475)). Qed.
