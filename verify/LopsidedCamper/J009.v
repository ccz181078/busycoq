From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 4072769283529 1 18192340233611) = Go 10916345146059 1 13822664752975.
Proof. native_cast_no_check (eq_refl (Go 10916345146059 1 13822664752975)). Qed.
