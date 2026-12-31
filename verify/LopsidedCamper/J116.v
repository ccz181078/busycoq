From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 138275282678977 1 148697251046682) = Go 268719538879087 1 20726896277080.
Proof. native_cast_no_check (eq_refl (Go 268719538879087 1 20726896277080)). Qed.
