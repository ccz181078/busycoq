From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment04 :
  accepts false w4 (section 4991 w3 credit) = true.
Proof. native_check_eq. Qed.
