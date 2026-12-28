From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment09 :
  accepts false w9 (section 4991 w8 credit) = true.
Proof. native_check_eq. Qed.
