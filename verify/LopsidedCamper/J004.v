From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 3615483462207 1 6280121028490) = Go 8273418736899 1 4096087886541.
Proof. native_cast_no_check (eq_refl (Go 8273418736899 1 4096087886541)). Qed.
