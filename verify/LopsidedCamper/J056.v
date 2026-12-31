From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 126829215019581 1 11709245927250) = Go 37952658836885 1 103059702495456.
Proof. native_cast_no_check (eq_refl (Go 37952658836885 1 103059702495456)). Qed.
