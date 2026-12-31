From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 74246259132251 1 106348521270680) = Go 7890773797424 2 175177907114463.
Proof. native_cast_no_check (eq_refl (Go 7890773797424 2 175177907114463)). Qed.
