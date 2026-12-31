From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 268719538879087 1 20726896277080) = Go 226904077791639 1 65016259321487.
Proof. native_cast_no_check (eq_refl (Go 226904077791639 1 65016259321487)). Qed.
