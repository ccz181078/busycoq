From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 107611848396433 1 137304368458542) = Go 23867922632827 1 223522194475052.
Proof. native_cast_no_check (eq_refl (Go 23867922632827 1 223522194475052)). Qed.
