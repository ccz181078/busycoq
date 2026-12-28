From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment08 :
  accepts false w8 (section 4991 w7 credit) = true.
Proof. native_check_eq. Qed.
