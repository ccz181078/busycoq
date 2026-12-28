From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment03 :
  accepts false w3 (section 4991 w2 credit) = true.
Proof. native_check_eq. Qed.
