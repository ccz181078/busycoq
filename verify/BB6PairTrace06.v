From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment06 :
  accepts false w6 (section 4991 w5 credit) = true.
Proof. native_check_eq. Qed.
