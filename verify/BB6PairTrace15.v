From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment15 :
  accepts false w15 (section 4991 w14 credit) = true.
Proof. native_check_eq. Qed.
