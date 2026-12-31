From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 26648779044235 1 238058643839034) = Go 97407226558929 1 169774096990617.
Proof. native_cast_no_check (eq_refl (Go 97407226558929 1 169774096990617)). Qed.
