From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment12 :
  accepts false w12 (section 4991 w11 credit) = true.
Proof. native_check_eq. Qed.
