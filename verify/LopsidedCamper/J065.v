From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 24552891356965 1 136250679602022) = Go 37260078832370 2 126017392708901.
Proof. native_cast_no_check (eq_refl (Go 37260078832370 2 126017392708901)). Qed.
