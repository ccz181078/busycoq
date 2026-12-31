From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 10662592424629 1 6654716624406) = Go 4788353513863 1 15002854670219.
Proof. native_cast_no_check (eq_refl (Go 4788353513863 1 15002854670219)). Qed.
