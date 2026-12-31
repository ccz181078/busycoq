From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 307279153632971 1 4432394280395) = Go 219559420913619 1 94626028154588.
Proof. native_cast_no_check (eq_refl (Go 219559420913619 1 94626028154588)). Qed.
