From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment01 :
  accepts false w1 (section 3991 w0 credit) = true.
Proof. native_check_eq. Qed.
