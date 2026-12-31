From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 98024603783443 1 164208918130020) = Go 26648779044235 1 238058643839034.
Proof. native_cast_no_check (eq_refl (Go 26648779044235 1 238058643839034)). Qed.
