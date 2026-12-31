From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 36353460226675 1 154136925848504) = Go 99525432160559 1 93438855157141.
Proof. native_cast_no_check (eq_refl (Go 99525432160559 1 93438855157141)). Qed.
