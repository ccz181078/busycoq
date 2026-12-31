From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 202119344408197 1 18057858207212) = Go 106249268933205 1 116401835585312.
Proof. native_cast_no_check (eq_refl (Go 106249268933205 1 116401835585312)). Qed.
