From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 60021440046314 2 9247791873077) = Go 16455873889954 2 55287260110081.
Proof. native_cast_no_check (eq_refl (Go 16455873889954 2 55287260110081)). Qed.
