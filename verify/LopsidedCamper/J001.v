From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 458222115325 1 2015678747475) = Go 1235590089559 1 3712211384197.
Proof. native_cast_no_check (eq_refl (Go 1235590089559 1 3712211384197)). Qed.
