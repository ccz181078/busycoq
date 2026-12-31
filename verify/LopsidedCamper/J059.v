From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 109064478827149 1 36895685111706) = Go 9889372836594 2 138544692116715.
Proof. native_cast_no_check (eq_refl (Go 9889372836594 2 138544692116715)). Qed.
