From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment05 :
  accepts false w5 (section 4991 w4 credit) = true.
Proof. native_check_eq. Qed.
