From Coq Require Import Uint63 NArith.
From BusyCoq.LopsidedCamper Require Import Fast.
Local Open Scope uint63_scope.
Lemma ok : prog 549755813888%N (Go 125004076657759 1 152072851496795) = Go 87319272744816 2 192231556448143.
Proof. native_cast_no_check (eq_refl (Go 87319272744816 2 192231556448143)). Qed.
