From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 10916345146059 1 13822664752975) = Go 26396582699208 2 816327845789.
Proof. native_cast_no_check (eq_refl (Go 26396582699208 2 816327845789)). Qed.
