From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 8273418736899 1 4096087886541) = Go 7224124137629 1 7619283053996.
Proof. native_cast_no_check (eq_refl (Go 7224124137629 1 7619283053996)). Qed.
