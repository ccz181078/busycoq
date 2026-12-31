From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 31035715341633 1 171824178093637) = Go 192735764429885 1 12598029179768.
Proof. native_cast_no_check (eq_refl (Go 192735764429885 1 12598029179768)). Qed.
