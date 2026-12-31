From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 107232449416337 1 70888430699177) = Go 74246259132251 1 106348521270680.
Proof. native_cast_no_check (eq_refl (Go 74246259132251 1 106348521270680)). Qed.
