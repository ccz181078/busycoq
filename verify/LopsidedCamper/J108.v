From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 97407226558929 1 169774096990617) = Go 126155747926089 1 143499476496319.
Proof. native_cast_no_check (eq_refl (Go 126155747926089 1 143499476496319)). Qed.
