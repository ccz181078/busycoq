From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 213892924143625 1 1336476221698) = Go 81788663948429 1 135914637311114.
Proof. native_cast_no_check (eq_refl (Go 81788663948429 1 135914637311114)). Qed.
