From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 106249268933205 1 116401835585312) = Go 55716822922193 1 169408183506617.
Proof. native_cast_no_check (eq_refl (Go 55716822922193 1 169408183506617)). Qed.
