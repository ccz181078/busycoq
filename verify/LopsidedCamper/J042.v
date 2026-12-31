From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 98597935393298 2 5305909046947) = Go 1332480205250 2 105045265280365.
Proof. native_cast_no_check (eq_refl (Go 1332480205250 2 105045265280365)). Qed.
