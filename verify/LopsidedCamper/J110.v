From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 142909450460015 1 129219674874381) = Go 167781528154162 2 106821498464633.
Proof. native_cast_no_check (eq_refl (Go 167781528154162 2 106821498464633)). Qed.
