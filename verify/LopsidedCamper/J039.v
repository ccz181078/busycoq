From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 69092616881618 2 27389523338194) = Go 10769208768811 1 88186834012122.
Proof. native_cast_no_check (eq_refl (Go 10769208768811 1 88186834012122)). Qed.
