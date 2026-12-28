From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment11 :
  accepts false w11 (section 4991 w10 credit) = true.
Proof. native_check_eq. Qed.
