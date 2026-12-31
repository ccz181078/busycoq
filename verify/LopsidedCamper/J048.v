From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 42734894837603 1 76012357030938) = Go 10616616787159 1 110604536799978.
Proof. native_cast_no_check (eq_refl (Go 10616616787159 1 110604536799978)). Qed.
