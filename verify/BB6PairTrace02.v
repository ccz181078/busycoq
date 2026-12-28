From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment02 :
  accepts false w2 (section 4991 w1 credit) = true.
Proof. native_check_eq. Qed.
