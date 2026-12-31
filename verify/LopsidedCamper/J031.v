From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 52805038843341 1 23885898724606) = Go 33420733410683 1 45744106089963.
Proof. native_cast_no_check (eq_refl (Go 33420733410683 1 45744106089963)). Qed.
