From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 272643948706751 1 29171994956873) = Go 240691931244781 1 63597913368406.
Proof. native_cast_no_check (eq_refl (Go 240691931244781 1 63597913368406)). Qed.
