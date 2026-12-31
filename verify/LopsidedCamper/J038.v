From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 16018431316267 1 77989808824057) = Go 69092616881618 2 27389523338194.
Proof. native_cast_no_check (eq_refl (Go 69092616881618 2 27389523338194)). Qed.
