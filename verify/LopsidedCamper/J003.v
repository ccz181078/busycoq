From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 5649816479647 1 1771886193675) = Go 3615483462207 1 6280121028490.
Proof. native_cast_no_check (eq_refl (Go 3615483462207 1 6280121028490)). Qed.
