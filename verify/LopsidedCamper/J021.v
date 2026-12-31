From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 13106861129559 1 38845065029575) = Go 5704451007373 1 48721375934753.
Proof. native_cast_no_check (eq_refl (Go 5704451007373 1 48721375934753)). Qed.
