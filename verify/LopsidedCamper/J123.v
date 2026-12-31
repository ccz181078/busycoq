From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 240691931244781 1 63597913368406) = Go 76228202198515 1 230535542908888.
Proof. native_cast_no_check (eq_refl (Go 76228202198515 1 230535542908888)). Qed.
