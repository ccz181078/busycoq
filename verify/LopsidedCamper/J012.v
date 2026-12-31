From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 18565310764034 2 11121499612095) = Go 9893546954768 2 22267164827984.
Proof. native_cast_no_check (eq_refl (Go 9893546954768 2 22267164827984)). Qed.
