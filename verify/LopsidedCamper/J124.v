From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 76228202198515 1 230535542908888) = Go 198301674575243 1 110935971649129.
Proof. native_cast_no_check (eq_refl (Go 198301674575243 1 110935971649129)). Qed.
