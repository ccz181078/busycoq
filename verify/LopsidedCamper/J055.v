From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 43336058476805 1 92728501320786) = Go 126829215019581 1 11709245927250.
Proof. native_cast_no_check (eq_refl (Go 126829215019581 1 11709245927250)). Qed.
