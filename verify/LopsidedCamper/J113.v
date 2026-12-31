From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 87319272744816 2 192231556448143) = Go 276457980030683 1 5566749848751.
Proof. native_cast_no_check (eq_refl (Go 276457980030683 1 5566749848751)). Qed.
