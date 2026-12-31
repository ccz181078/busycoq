From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 95317609668159 1 55590355614261) = Go 82704614452795 1 70677251793037.
Proof. native_cast_no_check (eq_refl (Go 82704614452795 1 70677251793037)). Qed.
