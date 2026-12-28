From BusyCoq Require Import Individual62 BB6PairEngine.
Import Visits.

Lemma segment14 :
  accepts false w14 (section 4991 w13 credit) = true.
Proof. native_check_eq. Qed.
