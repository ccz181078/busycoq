From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 72802621540043 1 11310018719530) = Go 17059370706867 1 69527170574680.
Proof. native_cast_no_check (eq_refl (Go 17059370706867 1 69527170574680)). Qed.
