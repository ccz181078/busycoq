From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 17059370706867 1 69527170574680) = Go 82927055448418 2 6133384680109.
Proof. native_cast_no_check (eq_refl (Go 82927055448418 2 6133384680109)). Qed.
