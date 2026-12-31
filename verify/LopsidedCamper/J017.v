From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 11235848623191 1 30820470968979) = Go 2947032382169 1 41583189320779.
Proof. native_cast_no_check (eq_refl (Go 2947032382169 1 41583189320779)). Qed.
