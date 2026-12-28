From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm26: halts_at_trans (TM_from_str "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_0RA---") c0 (F,1).
Proof. solve_halt' 19 10000 false 2%N (10^10)%N. Time Qed.
