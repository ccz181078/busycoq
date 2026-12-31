From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 9893546954768 2 22267164827984) = Go 5579191609818 2 29055423039168.
Proof. native_cast_no_check (eq_refl (Go 5579191609818 2 29055423039168)). Qed.
