From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 226850441911803 1 32909179476515) = Go 98024603783443 1 164208918130020.
Proof. native_cast_no_check (eq_refl (Go 98024603783443 1 164208918130020)). Qed.
