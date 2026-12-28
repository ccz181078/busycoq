From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm21: halts_at_trans (TM_from_str "1RB0RE_1LC0RF_0RE0LD_0LC0LB_1RA1LE_0RB---") c0 (F,1).
Proof. solve_halt. Time Qed.
