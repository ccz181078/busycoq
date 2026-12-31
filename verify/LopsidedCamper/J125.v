From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 198301674575243 1 110935971649129) = Go 307279153632971 1 4432394280395.
Proof. native_cast_no_check (eq_refl (Go 307279153632971 1 4432394280395)). Qed.
