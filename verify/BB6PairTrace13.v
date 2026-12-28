From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment13 :
  accepts false w13 (section 4991 w12 credit) = true.
Proof. native_check_eq. Qed.
