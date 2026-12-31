From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 7705474686322 2 103620074559906) = Go 24134555985349 1 89664893913282.
Proof. native_cast_no_check (eq_refl (Go 24134555985349 1 89664893913282)). Qed.
