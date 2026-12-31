From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 126155747926089 1 143499476496319) = Go 142909450460015 1 129219674874381.
Proof. native_cast_no_check (eq_refl (Go 142909450460015 1 129219674874381)). Qed.
