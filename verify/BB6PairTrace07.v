From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment07 :
  accepts false w7 (section 4991 w6 credit) = true.
Proof. native_check_eq. Qed.
