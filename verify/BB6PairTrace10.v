From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment10 :
  accepts false w10 (section 4991 w9 credit) = true.
Proof. native_check_eq. Qed.
