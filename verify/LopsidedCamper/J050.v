From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 1573124754879 1 122121929338067) = Go 21374708265986 2 104794245886640.
Proof. native_cast_no_check (eq_refl (Go 21374708265986 2 104794245886640)). Qed.
