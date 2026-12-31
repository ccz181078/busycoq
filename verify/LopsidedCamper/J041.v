From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 82462532523760 2 18967410947065) = Go 98597935393298 2 5305909046947.
Proof. native_cast_no_check (eq_refl (Go 98597935393298 2 5305909046947)). Qed.
