From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 7224124137629 1 7619283053996) = Go 10662592424629 1 6654716624406.
Proof. native_cast_no_check (eq_refl (Go 10662592424629 1 6654716624406)). Qed.
