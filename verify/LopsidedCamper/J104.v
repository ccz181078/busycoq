From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 150563805156567 1 106721914672943) = Go 226850441911803 1 32909179476515.
Proof. native_cast_no_check (eq_refl (Go 226850441911803 1 32909179476515)). Qed.
